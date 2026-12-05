module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faraz Khoshbakhtian, Hamidreza Validi,
   Mario Ventresca, Dionne Aleman, "Optimal design of vaccination policies: A case study for
   Newfoundland and Labrador", arXiv:2308.05204, https://arxiv.org/abs/2308.05204. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05204.PolyhedralFullDim

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Facet-Defining Inequalities of the 1-DCNDP Polytope $\mathcal{P}_1$

Formalization of the polyhedral facet characterization for the 1-DCNDP LP-relaxation polytope
$\mathcal{P}_1$ in `arXiv:2308.05204` (Section 2.1):
1. Proposition 2: the trivial inequalities $x_{uv} \ge 0$ (for $b \ge 2$),
   $y_v \ge 0$ (for $b \ge 1$), and $y_v \le 1$ (for $b \ge 2$) define facets of $\mathcal{P}_1$.
2. Proposition 3: the edge-cover inequalities
   $1 - y_u - y_v \le x_{uv}$ define facets of $\mathcal{P}_1$ for all $b \ge 1$.
3. Sharpness of the budget threshold $b \ge 2$ in Proposition 2: on the 3-vertex path $P_3$ with
   $b = 1$, neither $y_0 \le 1$ nor $x_{01} \ge 0$ is facet-defining.

## Main declarations

- Proposition 2 (trivial facets): `isFacet_oneDCNDPPolytope_edge_nonneg`,
  `isFacet_oneDCNDPPolytope_vertex_nonneg`, `isFacet_oneDCNDPPolytope_vertex_le_one`.
- Proposition 3 (edge-cover facets): `isFacet_oneDCNDPPolytope_edge_cover`.
- Sharpness on $P_3$ for $b = 1$: `path3Adj`, `path3Graph`,
  `not_isFacet_oneDCNDPPolytope_path3_vertex_le_one`,
  `not_isFacet_oneDCNDPPolytope_path3_edge_nonneg`.

## Source correspondence

`main.tex` (`arXiv:2308.05204`, Section 2.1):
- Proposition 2 (`\label{trivial_fd}` and Tables `table_aff_trivial_ineq_x` through
  `table_linIndep_atMostOne_ineq_y`): `isFacet_oneDCNDPPolytope_edge_nonneg`,
  `isFacet_oneDCNDPPolytope_vertex_nonneg`, `isFacet_oneDCNDPPolytope_vertex_le_one`.
- Proposition 3 (`\label{non_trivial_fd}` and Tables `table_aff_1b_ineq`,
  `table_linIndep_1b_ineq`): `isFacet_oneDCNDPPolytope_edge_cover`.
- Boundary sharpness for $b = 1$: `path3Graph`,
  `not_isFacet_oneDCNDPPolytope_path3_vertex_le_one`,
  `not_isFacet_oneDCNDPPolytope_path3_edge_nonneg`.
-/

public section

namespace Papers.arxiv_2308_05204

open Finset SimpleGraph Set

/-! ### Coordinate Functionals and Combinatorial Helpers -/

private abbrev edgeCoord {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    StrongDual ℝ ((G.edgeSet → ℝ) × (V → ℝ)) :=
  (ContinuousLinearMap.proj e).comp (ContinuousLinearMap.fst ℝ (G.edgeSet → ℝ) (V → ℝ))

private abbrev vertCoord {V : Type*} (G : SimpleGraph V) (v : V) :
    StrongDual ℝ ((G.edgeSet → ℝ) × (V → ℝ)) :=
  (ContinuousLinearMap.proj v).comp (ContinuousLinearMap.snd ℝ (G.edgeSet → ℝ) (V → ℝ))

private lemma card_subtype_ne_one {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  have hfilt : (Finset.univ.filter fun x : α ↦ x ≠ a) = Finset.univ.erase a := by ext x; simp
  rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ]

private lemma card_subtype_ne_two {α : Type*} [Fintype α] [DecidableEq α] {u v : α}
    (huv : u ≠ v) :
    Fintype.card {w : α // w ≠ u ∧ w ≠ v} = Fintype.card α - 2 := by
  have hfilt : (Finset.univ.filter fun w : α ↦ w ≠ u ∧ w ≠ v) =
      (Finset.univ.erase u).erase v := by ext w; simp [and_comm]
  rw [Fintype.card_subtype, hfilt,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  omega

private lemma two_le_card_of_ne {α : Type*} [Fintype α] {u v : α} (huv : u ≠ v) :
    2 ≤ Fintype.card α := by
  classical
  have hle := Finset.card_le_card (Finset.subset_univ ({u, v} : Finset α))
  rw [Finset.card_pair huv, Finset.card_univ] at hle
  exact hle

private lemma sum_ite_eq_or_eq_one {V : Type*} [Fintype V] [DecidableEq V] {u w : V}
    (huw : u ≠ w) :
    (∑ z : V, if z = u ∨ z = w then (1 : ℝ) else 0) = 2 := by
  have hsplit : ∀ z : V, (if z = u ∨ z = w then (1 : ℝ) else 0) =
      (if z = u then 1 else 0) + (if z = w then 1 else 0) := fun z ↦ by
    by_cases hzu : z = u
    · subst hzu; simp [huw]
    · by_cases hzw : z = w
      · subst hzw; simp [huw.symm]
      · simp [hzu, hzw]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  norm_num

private noncomputable def edgeOtherVertex {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (u v : V) (f : G.edgeSet) : V :=
  if f.1.out.1 ≠ u ∧ f.1.out.1 ≠ v then f.1.out.1 else f.1.out.2

private lemma edgeOtherVertex_mem_and_ne {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {u v : V} {e f : G.edgeSet} (he : s(u, v) = e.1) (hfe : f ≠ e) :
    edgeOtherVertex G u v f ∈ f.1 ∧ edgeOtherVertex G u v f ≠ u ∧ edgeOtherVertex G u v f ≠ v := by
  let a : V := f.1.out.1
  let b : V := f.1.out.2
  have hab_eq : s(a, b) = f.1 := Sym2.mk_fst_out_snd_out f.1
  have ha_mem : a ∈ f.1 := by rw [← hab_eq]; exact Sym2.mem_mk_left a b
  have hb_mem : b ∈ f.1 := by rw [← hab_eq]; exact Sym2.mem_mk_right a b
  have hab_adj : G.Adj a b := by change s(a, b) ∈ G.edgeSet; rw [hab_eq]; exact f.2
  have hab_ne : a ≠ b := G.ne_of_adj hab_adj
  dsimp only [edgeOtherVertex]
  split_ifs with ha
  · exact ⟨ha_mem, ha.1, ha.2⟩
  · refine ⟨hb_mem, ?_, ?_⟩
    · intro hbu
      rw [not_and_or, not_ne_iff, not_ne_iff] at ha
      apply hfe (Subtype.ext ?_)
      rw [← hab_eq, ← he]
      have hsub : s(f.1.out.1, f.1.out.2) = s(u, v) := by
        rw [hbu]
        rcases ha with hau | hav
        · exact absurd (hau.trans hbu.symm) hab_ne
        · rw [hav, Sym2.eq_swap]
      exact hsub
    · intro hbv
      rw [not_and_or, not_ne_iff, not_ne_iff] at ha
      apply hfe (Subtype.ext ?_)
      rw [← hab_eq, ← he]
      have hsub : s(f.1.out.1, f.1.out.2) = s(u, v) := by
        rw [hbv]
        rcases ha with hau | hav
        · rw [hau]
        · exact absurd (hav.trans hbv.symm) hab_ne
      exact hsub

private lemma edgeOtherVertex_single_mem_and_ne {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (v : V) (f : G.edgeSet) :
    edgeOtherVertex G v v f ∈ f.1 ∧ edgeOtherVertex G v v f ≠ v := by
  let a : V := f.1.out.1
  let b : V := f.1.out.2
  have hab_eq : s(a, b) = f.1 := Sym2.mk_fst_out_snd_out f.1
  have ha_mem : a ∈ f.1 := by rw [← hab_eq]; exact Sym2.mem_mk_left a b
  have hb_mem : b ∈ f.1 := by rw [← hab_eq]; exact Sym2.mem_mk_right a b
  have hab_adj : G.Adj a b := by change s(a, b) ∈ G.edgeSet; rw [hab_eq]; exact f.2
  have hab_ne : a ≠ b := G.ne_of_adj hab_adj
  dsimp only [edgeOtherVertex]
  split_ifs with ha
  · exact ⟨ha_mem, ha.1⟩
  · refine ⟨hb_mem, fun hbv ↦ ?_⟩
    rw [not_and_or, not_ne_iff] at ha
    rcases ha with hav | hav <;> exact hab_ne (hav.trans hbv.symm)

private lemma mem_polytope_of_binary {V : Type*} [Fintype V] (G : SimpleGraph V) {b : ℝ}
    {p : (G.edgeSet → ℝ) × (V → ℝ)}
    (hxbin : ∀ g, p.1 g = 0 ∨ p.1 g = 1) (hybin : ∀ z, p.2 z = 0 ∨ p.2 z = 1)
    (hadj : ∀ (a c : V) (hac : G.Adj a c),
      p.1 ⟨s(a, c), hac⟩ = 0 → p.2 a = 1 ∨ p.2 c = 1)
    (hbud : ∑ z : V, p.2 z ≤ b) :
    p ∈ oneDCNDPPolytope G b := by
  have hy0 : ∀ z, 0 ≤ p.2 z ∧ p.2 z ≤ 1 := fun z ↦ by
    rcases hybin z with h0 | h1
    · simp [h0]
    · simp [h1]
  refine ⟨fun g ↦ ?_, hy0, fun a c hac ↦ ?_, hbud⟩
  · rcases hxbin g with h0 | h1
    · simp [h0]
    · simp [h1]
  · rcases hxbin ⟨s(a, c), hac⟩ with hx0 | hx1
    · rw [hx0]; rcases hadj a c hac hx0 with ha1 | hc1 <;> linarith [(hy0 a).1, (hy0 c).1]
    · rw [hx1]; linarith [(hy0 a).1, (hy0 c).1]

private lemma single_edge_vert_mem {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableEq G.edgeSet] {b : ℝ} (hb : 1 ≤ b) (f₀ : G.edgeSet) {w₀ : V} (hw₀ : w₀ ∈ f₀.1) :
    ((fun g ↦ if g = f₀ then (0 : ℝ) else 1, fun z ↦ if z = w₀ then (1 : ℝ) else 0) :
      (G.edgeSet → ℝ) × (V → ℝ)) ∈ oneDCNDPPolytope G b := by
  refine mem_polytope_of_binary G
    (fun g ↦ by dsimp only; split_ifs <;> simp)
    (fun z ↦ by dsimp only; split_ifs <;> simp)
    (fun a c hac hx0 ↦ ?_)
    (by dsimp only; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; exact hb)
  dsimp only at hx0
  have hgf : (⟨s(a, c), hac⟩ : G.edgeSet) = f₀ := by split_ifs at hx0 <;> simp_all
  have hw_sac : w₀ ∈ s(a, c) := by
    have hval : s(a, c) = f₀.1 := congrArg Subtype.val hgf
    rw [hval]; exact hw₀
  rcases Sym2.mem_iff.mp hw_sac with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

private lemma single_vert_mem {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {b : ℝ} (hb : 1 ≤ b) (w₀ : V) :
    ((fun _ ↦ (1 : ℝ), fun z ↦ if z = w₀ then (1 : ℝ) else 0) :
      (G.edgeSet → ℝ) × (V → ℝ)) ∈ oneDCNDPPolytope G b :=
  mem_polytope_of_binary G (fun _ ↦ Or.inr rfl)
    (fun z ↦ by dsimp only; split_ifs <;> simp)
    (fun _ _ _ h ↦ absurd h one_ne_zero)
    (by dsimp only; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; exact hb)

private lemma isFacet_of_linearIndependent_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hPfull : Convex.IsFullDimensional P)
    (l : StrongDual ℝ E) (hl : l ≠ 0) (c : ℝ) (hle : ∀ p ∈ P, l p ≤ c)
    (hd_pos : 0 < Module.finrank ℝ E)
    {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = Module.finrank ℝ E - 1)
    (p₀ : E) (hp₀ : p₀ ∈ P ∩ {p | l p = c})
    (pts : ι → E) (hpts : ∀ i, pts i ∈ P ∩ {p | l p = c})
    (diff : ι → E) (hdiff : ∀ i, pts i - p₀ = diff i)
    (hli : LinearIndependent ℝ diff) :
    Convex.IsFacet P (P ∩ {p | l p = c}) := by
  let d : ℕ := Module.finrank ℝ E
  let eCast : Fin ((d - 1) + 1) ≃ Fin d := finCongr (Nat.sub_add_cancel hd_pos)
  let eι : Fin (d - 1) ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  let allPts : Fin ((d - 1) + 1) → E := Fin.cases p₀ fun j ↦ pts (eι j)
  have hall_mem : ∀ k : Fin ((d - 1) + 1), allPts k ∈ P ∩ {p | l p = c} :=
    Fin.cases hp₀ fun j ↦ hpts (eι j)
  have hsub_eq : (fun j : Fin (d - 1) ↦ allPts j.succ - allPts 0) = diff ∘ eι := by
    funext j
    dsimp only [allPts, Fin.cases_zero, Fin.cases_succ, Function.comp_apply]
    exact hdiff (eι j)
  have haff : AffineIndependent ℝ allPts := by
    apply affineIndependent_of_linearIndependent_sub
    rw [hsub_eq]
    exact hli.comp eι eι.injective
  exact isFacet_inter_hyperplane_of_affineIndependent hPfull l hl c hle
    (haff.comp_embedding eCast.symm.toEmbedding) fun i ↦ hall_mem (eCast.symm i)

/-! ### Shared Linear Independence Engine for Edge-Adjacent Facet Bases -/

private lemma linearIndependent_fin2_vert_edge {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableEq G.edgeSet] (e : G.edgeSet) {u v : V}
    (dFin : Fin 2 → (G.edgeSet → ℝ) × (V → ℝ))
    (hd_e : ∀ (i : Fin 2) (f : {f : G.edgeSet // f ≠ e}), (dFin i).1 f.1 = 0)
    (hd_w : ∀ (i : Fin 2) (w : {w : V // w ≠ u ∧ w ≠ v}), (dFin i).2 w.1 = 0)
    (yOther : {f : G.edgeSet // f ≠ e} → V)
    (hlin2 : ∀ a₀ a₁ : ℝ, a₀ * (dFin 0).2 u + a₁ * (dFin 1).2 u = 0 →
      a₀ * (dFin 0).2 v + a₁ * (dFin 1).2 v = 0 → a₀ = 0 ∧ a₁ = 0) :
    LinearIndependent ℝ (fun t : Fin 2 ⊕ {w : V // w ≠ u ∧ w ≠ v} ⊕ {f : G.edgeSet // f ≠ e} ↦
      match t with
      | Sum.inl i => dFin i
      | Sum.inr (Sum.inl w) => ((fun _ ↦ 0, fun z ↦ if z = w.1 then 1 else 0) :
          (G.edgeSet → ℝ) × (V → ℝ))
      | Sum.inr (Sum.inr f) =>
          ((fun g ↦ if g = f.1 then -1 else 0, fun z ↦ if z = yOther f then 1 else 0) :
            (G.edgeSet → ℝ) × (V → ℝ))) := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  have hf_zero : ∀ f₀ : {f : G.edgeSet // f ≠ e}, c (Sum.inr (Sum.inr f₀)) = 0 := by
    intro f₀
    have hcoord := congrFun (congrArg Prod.fst hsum) f₀.1
    rw [Prod.fst_sum, Fintype.sum_sum_type, Pi.add_apply, Fintype.sum_sum_type, Pi.add_apply,
      Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Fin.sum_univ_two] at hcoord
    have hf : ∀ f : {f : G.edgeSet // f ≠ e},
        c (Sum.inr (Sum.inr f)) * (if f₀.1 = f.1 then (-1 : ℝ) else 0) =
          if f = f₀ then -c (Sum.inr (Sum.inr f)) else 0 := fun f ↦ by
      by_cases hff : f = f₀
      · subst hff; simp
      · have hne : f₀.1 ≠ f.1 := fun h ↦ hff (Subtype.ext h.symm)
        simp [hff, hne]
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, hd_e, mul_zero,
      Finset.sum_const_zero, zero_add, Prod.fst_zero, Pi.zero_apply, hf, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, neg_eq_zero] at hcoord
    exact hcoord
  have hw_zero : ∀ w₀ : {w : V // w ≠ u ∧ w ≠ v}, c (Sum.inr (Sum.inl w₀)) = 0 := by
    intro w₀
    have hcoord := congrFun (congrArg Prod.snd hsum) w₀.1
    rw [Prod.snd_sum, Fintype.sum_sum_type, Pi.add_apply, Fintype.sum_sum_type, Pi.add_apply,
      Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Fin.sum_univ_two] at hcoord
    have hw : ∀ w : {w : V // w ≠ u ∧ w ≠ v},
        c (Sum.inr (Sum.inl w)) * (if w₀.1 = w.1 then (1 : ℝ) else 0) =
          if w = w₀ then c (Sum.inr (Sum.inl w)) else 0 := fun w ↦ by
      by_cases hww : w = w₀
      · subst hww; simp
      · have hne : w₀.1 ≠ w.1 := fun h ↦ hww (Subtype.ext h.symm)
        simp [hww, hne]
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, hd_w, hf_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Prod.snd_zero, Pi.zero_apply, hw,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoord
    simpa using hcoord
  have hu_coord := congrFun (congrArg Prod.snd hsum) u
  rw [Prod.snd_sum, Fintype.sum_sum_type, Pi.add_apply, Fintype.sum_sum_type, Pi.add_apply,
    Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Fin.sum_univ_two] at hu_coord
  simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, hw_zero, hf_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Prod.snd_zero, Pi.zero_apply] at hu_coord
  have hv_coord := congrFun (congrArg Prod.snd hsum) v
  rw [Prod.snd_sum, Fintype.sum_sum_type, Pi.add_apply, Fintype.sum_sum_type, Pi.add_apply,
    Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Fin.sum_univ_two] at hv_coord
  simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, hw_zero, hf_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Prod.snd_zero, Pi.zero_apply] at hv_coord
  obtain ⟨hc0, hc1⟩ := hlin2 _ _ hu_coord hv_coord
  rintro (i | w | f)
  · fin_cases i <;> assumption
  · exact hw_zero w
  · exact hf_zero f

/-! ### Proposition 2(1): Facet-Defining Property of $x_{uv} \ge 0$ for $b \ge 2$ -/

private noncomputable def edgeNonnegBase {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableEq G.edgeSet] (e : G.edgeSet) (u : V) : (G.edgeSet → ℝ) × (V → ℝ) :=
  (fun g ↦ if g = e then 0 else 1, fun z ↦ if z = u then 1 else 0)

private noncomputable def edgeNonnegPt {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableEq G.edgeSet] (e : G.edgeSet) (u v : V) :
    Fin 2 ⊕ {w : V // w ≠ u ∧ w ≠ v} ⊕ {f : G.edgeSet // f ≠ e} →
      (G.edgeSet → ℝ) × (V → ℝ)
  | Sum.inl 0 => (fun g ↦ if g = e then 0 else 1, fun z ↦ if z = v then 1 else 0)
  | Sum.inl 1 => (fun g ↦ if g = e then 0 else 1, fun z ↦ if z = u ∨ z = v then 1 else 0)
  | Sum.inr (Sum.inl w) =>
      (fun g ↦ if g = e then 0 else 1, fun z ↦ if z = u ∨ z = w.1 then 1 else 0)
  | Sum.inr (Sum.inr f) =>
      (fun g ↦ if g = e ∨ g = f.1 then 0 else 1,
        fun z ↦ if z = u ∨ z = edgeOtherVertex G u v f.1 then 1 else 0)

private lemma edgeNonnegPt_mem {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableEq G.edgeSet] {b : ℝ} (hb : 2 ≤ b) (e : G.edgeSet) {u v : V}
    (he : s(u, v) = e.1) (huv : u ≠ v)
    (t : Fin 2 ⊕ {w : V // w ≠ u ∧ w ≠ v} ⊕ {f : G.edgeSet // f ≠ e}) :
    edgeNonnegPt G e u v t ∈ oneDCNDPPolytope G b ∩ {p | p.1 e = 0} := by
  have he_end : ∀ (a c : V) (hac : G.Adj a c),
      (⟨s(a, c), hac⟩ : G.edgeSet) = e → (a = u ∨ a = v) ∧ (c = u ∨ c = v) ∧ a ≠ c := by
    intro a c _ hge
    rcases Sym2.eq_iff.mp ((congrArg Subtype.val hge).trans he.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl rfl, Or.inr rfl, huv⟩
    · exact ⟨Or.inr rfl, Or.inl rfl, huv.symm⟩
  rcases t with i | w | f
  · fin_cases i
    · exact ⟨single_edge_vert_mem G (by linarith) e (he ▸ Sym2.mem_mk_right u v),
        by simp [edgeNonnegPt]⟩
    · refine ⟨mem_polytope_of_binary G
        (fun g ↦ by simp only [edgeNonnegPt]; split_ifs <;> simp)
        (fun z ↦ by simp only [edgeNonnegPt]; split_ifs <;> simp)
        (fun a c hac hx0 ↦ ?_)
        (by simp only [edgeNonnegPt]; rw [sum_ite_eq_or_eq_one huv]; exact hb),
        by simp [edgeNonnegPt]⟩
      have hge : (⟨s(a, c), hac⟩ : G.edgeSet) = e := by
        simp only [edgeNonnegPt] at hx0; split_ifs at hx0 <;> simp_all
      exact Or.inl (by simp [edgeNonnegPt, (he_end a c hac hge).1])
  · refine ⟨mem_polytope_of_binary G
      (fun g ↦ by simp only [edgeNonnegPt]; split_ifs <;> simp)
      (fun z ↦ by simp only [edgeNonnegPt]; split_ifs <;> simp)
      (fun a c hac hx0 ↦ ?_)
      (by simp only [edgeNonnegPt]; rw [sum_ite_eq_or_eq_one w.2.1.symm]; exact hb),
      by simp [edgeNonnegPt]⟩
    have hge : (⟨s(a, c), hac⟩ : G.edgeSet) = e := by
      simp only [edgeNonnegPt] at hx0; split_ifs at hx0 <;> simp_all
    obtain ⟨ha, hc, hac_ne⟩ := he_end a c hac hge
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
    · exact absurd rfl hac_ne
    · exact Or.inl (by simp [edgeNonnegPt])
    · exact Or.inr (by simp [edgeNonnegPt])
    · exact absurd rfl hac_ne
  · obtain ⟨hw_mem, hwu, _⟩ := edgeOtherVertex_mem_and_ne G he f.2
    refine ⟨mem_polytope_of_binary G
      (fun g ↦ by simp only [edgeNonnegPt]; split_ifs <;> simp)
      (fun z ↦ by simp only [edgeNonnegPt]; split_ifs <;> simp)
      (fun a c hac hx0 ↦ ?_)
      (by simp only [edgeNonnegPt]; rw [sum_ite_eq_or_eq_one hwu.symm]; exact hb),
      by simp [edgeNonnegPt]⟩
    have hgef : (⟨s(a, c), hac⟩ : G.edgeSet) = e ∨ (⟨s(a, c), hac⟩ : G.edgeSet) = f.1 := by
      simp only [edgeNonnegPt] at hx0; split_ifs at hx0 <;> simp_all
    rcases hgef with hge | hgf
    · obtain ⟨ha, hc, hac_ne⟩ := he_end a c hac hge
      rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
      · exact absurd rfl hac_ne
      · exact Or.inl (by simp [edgeNonnegPt])
      · exact Or.inr (by simp [edgeNonnegPt])
      · exact absurd rfl hac_ne
    · have hw_sac : edgeOtherVertex G u v f.1 ∈ s(a, c) := by
        have hval : s(a, c) = f.1.1 := congrArg Subtype.val hgf
        rw [hval]; exact hw_mem
      rcases Sym2.mem_iff.mp hw_sac with rfl | rfl
      · exact Or.inl (by simp [edgeNonnegPt])
      · exact Or.inr (by simp [edgeNonnegPt])

/-- **Proposition 2(1) (`arXiv:2308.05204`)**: For `2 ≤ b` and any edge `e ∈ E`, the trivial
nonnegativity inequality `x_e ≥ 0` defines a facet of `𝒫₁`. -/
theorem isFacet_oneDCNDPPolytope_edge_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    {b : ℝ} (hb : 2 ≤ b) (e : G.edgeSet) :
    Convex.IsFacet (oneDCNDPPolytope G b) (oneDCNDPPolytope G b ∩ {p | p.1 e = 0}) := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let u : V := e.1.out.1
  let v : V := e.1.out.2
  have he : s(u, v) = e.1 := Sym2.mk_fst_out_snd_out e.1
  have hadj : G.Adj u v := by change s(u, v) ∈ G.edgeSet; rw [he]; exact e.2
  have huv : u ≠ v := G.ne_of_adj hadj
  let l : StrongDual ℝ ((G.edgeSet → ℝ) × (V → ℝ)) := -edgeCoord G e
  have heq : oneDCNDPPolytope G b ∩ {p | l p = 0} =
      oneDCNDPPolytope G b ∩ {p | p.1 e = 0} := by ext p; simp [l, edgeCoord]
  rw [← heq]
  have hd := finrank_oneDCNDP_ambient G
  have hm : 1 ≤ Fintype.card G.edgeSet := Fintype.card_pos_iff.mpr ⟨e⟩
  have hn : 2 ≤ Fintype.card V := two_le_card_of_ne huv
  let dFin : Fin 2 → (G.edgeSet → ℝ) × (V → ℝ)
    | 0 => (fun _ ↦ 0, fun z ↦ if z = v then 1 else if z = u then -1 else 0)
    | 1 => (fun _ ↦ 0, fun z ↦ if z = v then 1 else 0)
  let diff : Fin 2 ⊕ {w : V // w ≠ u ∧ w ≠ v} ⊕ {f : G.edgeSet // f ≠ e} →
      (G.edgeSet → ℝ) × (V → ℝ)
    | Sum.inl i => dFin i
    | Sum.inr (Sum.inl w) => (fun _ ↦ 0, fun z ↦ if z = w.1 then 1 else 0)
    | Sum.inr (Sum.inr f) =>
        (fun g ↦ if g = f.1 then -1 else 0,
          fun z ↦ if z = edgeOtherVertex G u v f.1 then 1 else 0)
  refine isFacet_of_linearIndependent_sub (isFullDimensional_oneDCNDPPolytope G (by linarith)) l
    (fun h0 ↦ by have hval := DFunLike.congr_fun h0 ((fun _ ↦ 1, fun _ ↦ 0)); simp [l] at hval)
    0 (fun p hp ↦ by change -p.1 e ≤ 0; linarith [hp.1 e]) (by omega)
    (by rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, card_subtype_ne_two huv,
          card_subtype_ne_one e, hd]; omega)
    (edgeNonnegBase G e u)
    (heq ▸ ⟨single_edge_vert_mem G (by linarith) e (he ▸ Sym2.mem_mk_left u v),
      by simp [edgeNonnegBase]⟩)
    (edgeNonnegPt G e u v) (fun t ↦ heq ▸ edgeNonnegPt_mem G hb e he huv t) diff
    (fun t ↦ by
      ext x
      · rcases t with i | w | f
        · fin_cases i <;> simp [edgeNonnegPt, edgeNonnegBase, diff, dFin]
        · simp [edgeNonnegPt, edgeNonnegBase, diff]
        · dsimp only [edgeNonnegPt, edgeNonnegBase, diff, Prod.fst_sub, Pi.sub_apply]
          have hfe : f.1 ≠ e := f.2
          by_cases hxe : x = e <;> by_cases hxf : x = f.1 <;> simp_all
      · rcases t with i | w | f
        · fin_cases i
          · dsimp only [edgeNonnegPt, edgeNonnegBase, diff, dFin, Prod.snd_sub, Pi.sub_apply]
            by_cases hxv : x = v <;> by_cases hxu : x = u <;> simp_all
          · dsimp only [edgeNonnegPt, edgeNonnegBase, diff, dFin, Prod.snd_sub, Pi.sub_apply]
            by_cases hxv : x = v <;> by_cases hxu : x = u <;> simp_all
        · dsimp only [edgeNonnegPt, edgeNonnegBase, diff, Prod.snd_sub, Pi.sub_apply]
          have hwu : w.1 ≠ u := w.2.1
          by_cases hxu : x = u <;> by_cases hxw : x = w.1 <;> simp_all
        · dsimp only [edgeNonnegPt, edgeNonnegBase, diff, Prod.snd_sub, Pi.sub_apply]
          have hfwu : edgeOtherVertex G u v f.1 ≠ u := (edgeOtherVertex_mem_and_ne G he f.2).2.1
          by_cases hxu : x = u <;> by_cases hxw : x = edgeOtherVertex G u v f.1 <;> simp_all)
    (linearIndependent_fin2_vert_edge G e (u := u) (v := v) dFin
      (fun i _ ↦ by fin_cases i <;> rfl)
      (fun i w ↦ by fin_cases i <;> simp [dFin, w.2.1, w.2.2])
      (fun f ↦ edgeOtherVertex G u v f.1)
      (fun a₀ a₁ hu hv ↦ by
        simp only [dFin, huv, ↓reduceIte] at hu hv
        exact ⟨by linarith, by linarith⟩))

/-! ### Proposition 2(2) and 2(3): Facet-Defining Properties of $y_v \ge 0$ and $y_v \le 1$ -/

private noncomputable def vertNonnegPt {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableEq G.edgeSet] (v : V) :
    G.edgeSet ⊕ {w : V // w ≠ v} → (G.edgeSet → ℝ) × (V → ℝ)
  | Sum.inl f =>
      (fun g ↦ if g = f then 0 else 1, fun z ↦ if z = edgeOtherVertex G v v f then 1 else 0)
  | Sum.inr w => (fun _ ↦ 1, fun z ↦ if z = w.1 then 1 else 0)

private noncomputable def vertAtMostOnePt {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableEq G.edgeSet] (v : V) :
    G.edgeSet ⊕ {w : V // w ≠ v} → (G.edgeSet → ℝ) × (V → ℝ)
  | Sum.inl f =>
      (fun g ↦ if g = f then 0 else 1,
        fun z ↦ if z = v ∨ z = edgeOtherVertex G v v f then 1 else 0)
  | Sum.inr w => (fun _ ↦ 1, fun z ↦ if z = v ∨ z = w.1 then 1 else 0)

private noncomputable def vertBoundDiff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableEq G.edgeSet] (v : V) :
    G.edgeSet ⊕ {w : V // w ≠ v} → (G.edgeSet → ℝ) × (V → ℝ)
  | Sum.inl f =>
      (fun g ↦ if g = f then -1 else 0, fun z ↦ if z = edgeOtherVertex G v v f then 1 else 0)
  | Sum.inr w => (fun _ ↦ 0, fun z ↦ if z = w.1 then 1 else 0)

private lemma linearIndependent_vertBoundDiff {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableEq G.edgeSet] (v : V) :
    LinearIndependent ℝ (vertBoundDiff G v) := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  have hf_zero : ∀ f₀ : G.edgeSet, c (Sum.inl f₀) = 0 := by
    intro f₀
    have hcoord := congrFun (congrArg Prod.fst hsum) f₀
    rw [Prod.fst_sum, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
      at hcoord
    have hf : ∀ f : G.edgeSet,
        (c (Sum.inl f) • vertBoundDiff G v (Sum.inl f)).1 f₀ =
          if f = f₀ then -c (Sum.inl f) else 0 := fun f ↦ by
      dsimp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, vertBoundDiff]
      by_cases hff : f = f₀
      · subst hff; simp
      · have hne : f₀ ≠ f := Ne.symm hff
        simp [hff, hne]
    have hw : ∀ w : {w : V // w ≠ v},
        (c (Sum.inr w) • vertBoundDiff G v (Sum.inr w)).1 f₀ = 0 := fun w ↦ by
      simp [vertBoundDiff]
    simp only [hf, hw, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      add_zero, Prod.fst_zero, Pi.zero_apply, neg_eq_zero] at hcoord
    exact hcoord
  have hw_zero : ∀ w₀ : {w : V // w ≠ v}, c (Sum.inr w₀) = 0 := by
    intro w₀
    have hcoord := congrFun (congrArg Prod.snd hsum) w₀.1
    rw [Prod.snd_sum, Fintype.sum_sum_type, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
      at hcoord
    have hw : ∀ w : {w : V // w ≠ v},
        (c (Sum.inr w) • vertBoundDiff G v (Sum.inr w)).2 w₀.1 =
          if w = w₀ then c (Sum.inr w) else 0 := fun w ↦ by
      dsimp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, vertBoundDiff]
      by_cases hww : w = w₀
      · subst hww; simp
      · have hne : w₀.1 ≠ w.1 := fun h ↦ hww (Subtype.ext h.symm)
        simp [hww, hne]
    simp only [hf_zero, zero_smul, Prod.snd_zero, Pi.zero_apply, Finset.sum_const_zero, zero_add,
      hw, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoord
    exact hcoord
  rintro (f | w)
  · exact hf_zero f
  · exact hw_zero w

/-- **Proposition 2(2) (`arXiv:2308.05204`)**: For `1 ≤ b` and any vertex `v ∈ V`, the trivial
nonnegativity inequality `y_v ≥ 0` defines a facet of `𝒫₁`. -/
theorem isFacet_oneDCNDPPolytope_vertex_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    {b : ℝ} (hb : 1 ≤ b) (v : V) :
    Convex.IsFacet (oneDCNDPPolytope G b) (oneDCNDPPolytope G b ∩ {p | p.2 v = 0}) := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let l : StrongDual ℝ ((G.edgeSet → ℝ) × (V → ℝ)) := -vertCoord G v
  have heq : oneDCNDPPolytope G b ∩ {p | l p = 0} =
      oneDCNDPPolytope G b ∩ {p | p.2 v = 0} := by ext p; simp [l, vertCoord]
  rw [← heq]
  have hd := finrank_oneDCNDP_ambient G
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  refine isFacet_of_linearIndependent_sub (isFullDimensional_oneDCNDPPolytope G hb) l
    (fun h0 ↦ by have hval := DFunLike.congr_fun h0 ((fun _ ↦ 0, fun _ ↦ 1)); simp [l] at hval)
    0 (fun p hp ↦ by change -p.2 v ≤ 0; linarith [(hp.2.1 v).1]) (by omega)
    (by rw [Fintype.card_sum, card_subtype_ne_one v, hd]; omega)
    (fun _ ↦ 1, fun _ ↦ 0)
    (heq ▸ ⟨⟨fun _ ↦ zero_le_one, fun _ ↦ ⟨le_rfl, zero_le_one⟩,
      fun _ _ _ ↦ by simp, by simp; linarith⟩, rfl⟩)
    (vertNonnegPt G v)
    (fun t ↦ heq ▸ by
      rcases t with f | w
      · obtain ⟨hw_mem, hwv⟩ := edgeOtherVertex_single_mem_and_ne G v f
        exact ⟨single_edge_vert_mem G hb f hw_mem, by simp [vertNonnegPt, hwv.symm]⟩
      · exact ⟨single_vert_mem G hb w.1, by simp [vertNonnegPt, w.2.symm]⟩)
    (vertBoundDiff G v)
    (fun t ↦ by
      ext x
      · rcases t with f | w
        · dsimp only [vertNonnegPt, vertBoundDiff, Prod.fst_sub, Pi.sub_apply]
          by_cases hxf : x = f <;> simp [hxf]
        · simp [vertNonnegPt, vertBoundDiff]
      · rcases t with f | w <;> simp [vertNonnegPt, vertBoundDiff])
    (linearIndependent_vertBoundDiff G v)

/-- **Proposition 2(3) (`arXiv:2308.05204`)**: For `2 ≤ b` and any vertex `v ∈ V`, the trivial
upper-bound inequality `y_v ≤ 1` defines a facet of `𝒫₁`. -/
theorem isFacet_oneDCNDPPolytope_vertex_le_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    {b : ℝ} (hb : 2 ≤ b) (v : V) :
    Convex.IsFacet (oneDCNDPPolytope G b) (oneDCNDPPolytope G b ∩ {p | p.2 v = 1}) := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let l : StrongDual ℝ ((G.edgeSet → ℝ) × (V → ℝ)) := vertCoord G v
  have heq : oneDCNDPPolytope G b ∩ {p | l p = 1} =
      oneDCNDPPolytope G b ∩ {p | p.2 v = 1} := by ext p; simp [l, vertCoord]
  rw [← heq]
  have hd := finrank_oneDCNDP_ambient G
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  refine isFacet_of_linearIndependent_sub (isFullDimensional_oneDCNDPPolytope G (by linarith)) l
    (fun h0 ↦ by have hval := DFunLike.congr_fun h0 ((fun _ ↦ 0, fun _ ↦ 1)); simp [l] at hval)
    1 (fun p hp ↦ (hp.2.1 v).2) (by omega)
    (by rw [Fintype.card_sum, card_subtype_ne_one v, hd]; omega)
    (fun _ ↦ 1, fun z ↦ if z = v then 1 else 0)
    (heq ▸ ⟨single_vert_mem G (by linarith) v, by simp [l, vertCoord]⟩)
    (vertAtMostOnePt G v)
    (fun t ↦ heq ▸ by
      rcases t with f | w
      · obtain ⟨hw_mem, hwv⟩ := edgeOtherVertex_single_mem_and_ne G v f
        refine ⟨mem_polytope_of_binary G
          (fun g ↦ by dsimp [vertAtMostOnePt]; split_ifs <;> simp)
          (fun z ↦ by dsimp [vertAtMostOnePt]; split_ifs <;> simp)
          (fun a c hac hx0 ↦ ?_)
          (by dsimp [vertAtMostOnePt]; rw [sum_ite_eq_or_eq_one hwv.symm]; exact hb),
          by simp [l, vertCoord, vertAtMostOnePt]⟩
        have hgf : (⟨s(a, c), hac⟩ : G.edgeSet) = f := by
          dsimp [vertAtMostOnePt] at hx0; split_ifs at hx0 <;> simp_all
        have hw_sac : edgeOtherVertex G v v f ∈ s(a, c) := by
          have hval : s(a, c) = f.1 := congrArg Subtype.val hgf
          rw [hval]; exact hw_mem
        rcases Sym2.mem_iff.mp hw_sac with rfl | rfl
        · exact Or.inl (by simp [vertAtMostOnePt])
        · exact Or.inr (by simp [vertAtMostOnePt])
      · exact ⟨mem_polytope_of_binary G (fun _ ↦ Or.inr rfl)
          (fun z ↦ by dsimp [vertAtMostOnePt]; split_ifs <;> simp)
          (fun _ _ _ h ↦ absurd h one_ne_zero)
          (by dsimp [vertAtMostOnePt]; rw [sum_ite_eq_or_eq_one w.2.symm]; exact hb),
          by simp [l, vertCoord, vertAtMostOnePt]⟩)
    (vertBoundDiff G v)
    (fun t ↦ by
      ext x
      · rcases t with f | w
        · dsimp only [vertAtMostOnePt, vertBoundDiff, Prod.fst_sub, Pi.sub_apply]
          by_cases hxf : x = f <;> simp [hxf]
        · simp [vertAtMostOnePt, vertBoundDiff]
      · rcases t with f | w
        · obtain ⟨_, hwv⟩ := edgeOtherVertex_single_mem_and_ne G v f
          dsimp only [vertAtMostOnePt, vertBoundDiff, Prod.snd_sub, Pi.sub_apply]
          by_cases hxv : x = v <;> by_cases hxw : x = edgeOtherVertex G v v f <;> simp_all
        · dsimp only [vertAtMostOnePt, vertBoundDiff, Prod.snd_sub, Pi.sub_apply]
          have hwv : w.1 ≠ v := w.2
          by_cases hxv : x = v <;> by_cases hxw : x = w.1 <;> simp_all)
    (linearIndependent_vertBoundDiff G v)

/-! ### Proposition 3: Facet-Defining Property of $1 - y_u - y_v \le x_{uv}$ for $b \ge 1$ -/

private noncomputable def edgeCoverPt {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableEq G.edgeSet] (e : G.edgeSet) (u v : V) :
    Fin 2 ⊕ {w : V // w ≠ u ∧ w ≠ v} ⊕ {f : G.edgeSet // f ≠ e} →
      (G.edgeSet → ℝ) × (V → ℝ)
  | Sum.inl 0 => (fun g ↦ if g = e then 0 else 1, fun z ↦ if z = u then 1 else 0)
  | Sum.inl 1 => (fun g ↦ if g = e then 0 else 1, fun z ↦ if z = v then 1 else 0)
  | Sum.inr (Sum.inl w) => (fun _ ↦ 1, fun z ↦ if z = w.1 then 1 else 0)
  | Sum.inr (Sum.inr f) =>
      (fun g ↦ if g = f.1 then 0 else 1,
        fun z ↦ if z = edgeOtherVertex G u v f.1 then 1 else 0)

/-- **Proposition 3 (`arXiv:2308.05204`)**: For `1 ≤ b` and any edge `{u, v} ∈ E`, the edge-cover
inequality `1 - y_u - y_v ≤ x_{uv}` defines a facet of `𝒫₁`. -/
theorem isFacet_oneDCNDPPolytope_edge_cover {V : Type*} [Fintype V] (G : SimpleGraph V)
    {b : ℝ} (hb : 1 ≤ b) {u v : V} (huv_adj : G.Adj u v) :
    Convex.IsFacet (oneDCNDPPolytope G b)
      (oneDCNDPPolytope G b ∩ {p | 1 - p.2 u - p.2 v = p.1 ⟨s(u, v), huv_adj⟩}) := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let e : G.edgeSet := ⟨s(u, v), huv_adj⟩
  have he : s(u, v) = e.1 := rfl
  have huv : u ≠ v := G.ne_of_adj huv_adj
  let l : StrongDual ℝ ((G.edgeSet → ℝ) × (V → ℝ)) :=
    -edgeCoord G e - vertCoord G u - vertCoord G v
  have heq : oneDCNDPPolytope G b ∩ {p | l p = -1} =
      oneDCNDPPolytope G b ∩ {p | 1 - p.2 u - p.2 v = p.1 e} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    change -p.1 e - p.2 u - p.2 v = -1 ↔ 1 - p.2 u - p.2 v = p.1 e
    constructor <;> intro h <;> linarith
  rw [← heq]
  have hd := finrank_oneDCNDP_ambient G
  have hm : 1 ≤ Fintype.card G.edgeSet := Fintype.card_pos_iff.mpr ⟨e⟩
  have hn : 2 ≤ Fintype.card V := two_le_card_of_ne huv
  let dFin : Fin 2 → (G.edgeSet → ℝ) × (V → ℝ)
    | 0 => (fun g ↦ if g = e then -1 else 0, fun z ↦ if z = u then 1 else 0)
    | 1 => (fun g ↦ if g = e then -1 else 0, fun z ↦ if z = v then 1 else 0)
  refine isFacet_of_linearIndependent_sub (isFullDimensional_oneDCNDPPolytope G hb) l
    (fun h0 ↦ by have hval := DFunLike.congr_fun h0 ((fun _ ↦ 1, fun _ ↦ 0)); simp [l] at hval)
    (-1) (fun p hp ↦ by change -p.1 e - p.2 u - p.2 v ≤ -1; linarith [hp.2.2.1 u v huv_adj])
    (by omega)
    (by rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, card_subtype_ne_two huv,
          card_subtype_ne_one e, hd]; omega)
    (fun _ ↦ 1, fun _ ↦ 0)
    (heq ▸ ⟨⟨fun _ ↦ zero_le_one, fun _ ↦ ⟨le_rfl, zero_le_one⟩,
      fun _ _ _ ↦ by simp, by simp; linarith⟩, by simp⟩)
    (edgeCoverPt G e u v)
    (fun t ↦ heq ▸ by
      rcases t with i | w | f
      · fin_cases i
        · exact ⟨single_edge_vert_mem G hb e (Sym2.mem_mk_left u v),
            by simp [edgeCoverPt, huv.symm]⟩
        · exact ⟨single_edge_vert_mem G hb e (Sym2.mem_mk_right u v),
            by simp [edgeCoverPt, huv]⟩
      · exact ⟨single_vert_mem G hb w.1, by simp [edgeCoverPt, w.2.1.symm, w.2.2.symm]⟩
      · obtain ⟨hw_mem, hwu, hwv⟩ := edgeOtherVertex_mem_and_ne G he f.2
        exact ⟨single_edge_vert_mem G hb f.1 hw_mem,
          by simp [edgeCoverPt, hwu.symm, hwv.symm, f.2.symm]⟩)
    _
    (fun t ↦ by
      ext x
      · rcases t with i | w | f
        · fin_cases i <;>
            (dsimp only [edgeCoverPt, dFin, Prod.fst_sub, Pi.sub_apply];
              by_cases hxe : x = e <;> simp [hxe])
        · simp [edgeCoverPt]
        · dsimp only [edgeCoverPt, Prod.fst_sub, Pi.sub_apply]
          by_cases hxf : x = f.1 <;> simp [hxf]
      · rcases t with i | w | f
        · fin_cases i <;> simp [edgeCoverPt, dFin]
        · simp [edgeCoverPt]
        · simp [edgeCoverPt])
    (linearIndependent_fin2_vert_edge G e (u := u) (v := v) dFin
      (fun i f ↦ by fin_cases i <;> simp [dFin, f.2])
      (fun i w ↦ by fin_cases i <;> simp [dFin, w.2.1, w.2.2])
      (fun f ↦ edgeOtherVertex G u v f.1)
      (fun a₀ a₁ hu hv ↦ by
        simp only [dFin, huv, huv.symm, ↓reduceIte] at hu hv
        exact ⟨by linarith, by linarith⟩))

/-! ### Sharpness of $b \ge 2$ in Proposition 2 on $P_3$ -/

/-- Adjacency relation of the 3-vertex path graph $P_3$ (`0 — 1 — 2`). -/
@[expose, reducible] def path3Adj (u v : Fin 3) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

/-- Definitional unfolding of `path3Adj`. -/
theorem path3Adj_def (u v : Fin 3) :
    path3Adj u v =
      ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) := rfl

/-- The 3-vertex path graph $P_3$ on `Fin 3` with edges `{0, 1}` and `{1, 2}`. -/
@[expose] def path3Graph : SimpleGraph (Fin 3) where
  Adj := path3Adj
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [path3Adj]⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp [path3Adj] at h⟩

/-- Adjacency characterization for `path3Graph`. -/
@[simp]
theorem path3Graph_adj (u v : Fin 3) :
    path3Graph.Adj u v ↔ path3Adj u v := Iff.rfl

instance instDecidableRelPath3Adj : DecidableRel path3Graph.Adj :=
  fun u v ↦ by dsimp [path3Graph, path3Adj]; infer_instance

private def path3Edge01 : path3Graph.edgeSet := ⟨s(0, 1), by simp [path3Graph, path3Adj]⟩

private def path3Edge12 : path3Graph.edgeSet := ⟨s(1, 2), by simp [path3Graph, path3Adj]⟩

private lemma path3Edge01_ne_path3Edge12 : path3Edge01 ≠ path3Edge12 := by
  intro h
  have hval : (s(0, 1) : Sym2 (Fin 3)) = s(1, 2) := congrArg Subtype.val h
  rw [Sym2.eq_iff] at hval
  rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩ <;> contradiction

private lemma path3Graph_edgeSet_eq :
    ∀ e : path3Graph.edgeSet, e = path3Edge01 ∨ e = path3Edge12 := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, path3Graph_adj] at he
    fin_cases a <;> fin_cases b <;> simp [path3Adj] at he
    · exact Or.inl (Subtype.ext rfl)
    · exact Or.inl (Subtype.ext Sym2.eq_swap)
    · exact Or.inr (Subtype.ext rfl)
    · exact Or.inr (Subtype.ext Sym2.eq_swap)

private lemma card_path3Graph_edgeSet : Fintype.card path3Graph.edgeSet = 2 := by
  have huniv : (Finset.univ : Finset path3Graph.edgeSet) = {path3Edge01, path3Edge12} := by
    ext e; simp [path3Graph_edgeSet_eq e]
  rw [← Finset.card_univ, huniv, Finset.card_pair path3Edge01_ne_path3Edge12]

private lemma affineDim_oneDCNDPPolytope_path3 :
    Convex.affineDim (oneDCNDPPolytope path3Graph 1) = 5 := by
  have hfull : Convex.IsFullDimensional (oneDCNDPPolytope path3Graph 1) :=
    isFullDimensional_oneDCNDPPolytope path3Graph le_rfl
  have hvec : vectorSpan ℝ (oneDCNDPPolytope path3Graph 1) = ⊤ := by
    rw [← direction_affineSpan, hfull]; simp
  rw [Convex.affineDim_def, hvec, finrank_top, finrank_oneDCNDP_ambient path3Graph,
    card_path3Graph_edgeSet, Fintype.card_fin]

/-- **Sharpness of `b ≥ 2` in Proposition 2(3)**: on `P_3` with budget `b = 1`, the inequality
`y_0 ≤ 1` is not facet-defining because `y_0 = 1` forces `y_1 = y_2 = 0`, collapsing the face
dimension to at most `2 < 4`. -/
theorem not_isFacet_oneDCNDPPolytope_path3_vertex_le_one :
    ¬ Convex.IsFacet (oneDCNDPPolytope path3Graph 1)
      (oneDCNDPPolytope path3Graph 1 ∩ {p | p.2 0 = 1}) := by
  intro hfacet
  let F := oneDCNDPPolytope path3Graph 1 ∩ {p | p.2 0 = 1}
  have hy_fixed : ∀ p ∈ F, p.2 = ![1, 0, 0] := by
    rintro p ⟨hp, hy0⟩
    dsimp only [Set.mem_ofPred_eq] at hy0
    have hsum : p.2 0 + p.2 1 + p.2 2 ≤ 1 := by simpa [Fin.sum_univ_three] using hp.2.2.2
    have hy1 : p.2 1 = 0 := by linarith [(hp.2.1 1).1, (hp.2.1 2).1]
    have hy2 : p.2 2 = 0 := by linarith [(hp.2.1 1).1, (hp.2.1 2).1]
    ext i; fin_cases i <;> simp [hy0, hy1, hy2]
  have hspan_le : vectorSpan ℝ F ≤
      LinearMap.range (LinearMap.inl ℝ (path3Graph.edgeSet → ℝ) (Fin 3 → ℝ)) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨q, hq, r, hr, rfl⟩
    refine ⟨q.1 - r.1, ?_⟩
    ext i
    · rfl
    · simp [vsub_eq_sub, hy_fixed q hq, hy_fixed r hr]
  have hadim_le : Convex.affineDim F ≤ 2 := by
    calc
      Convex.affineDim F = Module.finrank ℝ (vectorSpan ℝ F) := rfl
      _ ≤ Module.finrank ℝ
            (LinearMap.range (LinearMap.inl ℝ (path3Graph.edgeSet → ℝ) (Fin 3 → ℝ))) :=
          Submodule.finrank_mono hspan_le
      _ ≤ Module.finrank ℝ (path3Graph.edgeSet → ℝ) := LinearMap.finrank_range_le _
      _ = 2 := by rw [Module.finrank_pi, card_path3Graph_edgeSet]
  have hdim_eq : Convex.affineDim F + 1 = Convex.affineDim (oneDCNDPPolytope path3Graph 1) :=
    hfacet.2.2.2
  rw [affineDim_oneDCNDPPolytope_path3] at hdim_eq
  omega

/-- **Sharpness of `b ≥ 2` in Proposition 2(1)**: on `P_3` with budget `b = 1`, the inequality
`x_{01} ≥ 0` is not facet-defining because `x_{01} = 0` forces `y_0 + y_1 = 1` and `y_2 = 0`,
collapsing the face dimension to at most `2 < 4`. -/
theorem not_isFacet_oneDCNDPPolytope_path3_edge_nonneg :
    ¬ Convex.IsFacet (oneDCNDPPolytope path3Graph 1)
      (oneDCNDPPolytope path3Graph 1 ∩
        {p | p.1 ⟨s(0, 1), by simp [path3Graph, path3Adj]⟩ = 0}) := by
  intro hfacet
  let F := oneDCNDPPolytope path3Graph 1 ∩
    {p | p.1 ⟨s(0, 1), by simp [path3Graph, path3Adj]⟩ = 0}
  have hcoords : ∀ p ∈ F, p.1 path3Edge01 = 0 ∧ p.2 0 + p.2 1 = 1 ∧ p.2 2 = 0 := by
    rintro p ⟨hp, hx01⟩
    dsimp only [Set.mem_ofPred_eq] at hx01
    have hcov : 1 - p.2 0 - p.2 1 ≤ p.1 path3Edge01 :=
      hp.2.2.1 0 1 (by simp [path3Graph, path3Adj])
    dsimp only [path3Edge01] at hcov
    have hsum : p.2 0 + p.2 1 + p.2 2 ≤ 1 := by simpa [Fin.sum_univ_three] using hp.2.2.2
    exact ⟨hx01, by linarith [(hp.2.1 2).1], by linarith [(hp.2.1 2).1]⟩
  let φ : (ℝ × ℝ) →ₗ[ℝ] (path3Graph.edgeSet → ℝ) × (Fin 3 → ℝ) :=
    { toFun := fun at_ ↦ (fun e ↦ if e = path3Edge01 then 0 else at_.1, ![at_.2, -at_.2, 0])
      map_add' := fun x y ↦ by
        ext e
        · dsimp only [Prod.fst_add, Pi.add_apply]; split_ifs <;> ring
        · fin_cases e <;> simp [add_comm]
      map_smul' := fun c x ↦ by
        ext e
        · dsimp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring
        · fin_cases e <;> simp }
  have hspan_le : vectorSpan ℝ F ≤ LinearMap.range φ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨q, hq, r, hr, rfl⟩
    obtain ⟨hq01, hq_sum, hq2⟩ := hcoords q hq
    obtain ⟨hr01, hr_sum, hr2⟩ := hcoords r hr
    refine ⟨(q.1 path3Edge12 - r.1 path3Edge12, q.2 0 - r.2 0), ?_⟩
    ext i
    · dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, vsub_eq_sub, Prod.fst_sub, Pi.sub_apply]
      rcases path3Graph_edgeSet_eq i with rfl | rfl
      · simp [hq01, hr01]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h path3Edge01_ne_path3Edge12.symm]
    · dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, vsub_eq_sub, Prod.snd_sub, Pi.sub_apply]
      fin_cases i
      · simp
      · simp; linarith
      · simp [hq2, hr2]
  have hadim_le : Convex.affineDim F ≤ 2 := by
    calc
      Convex.affineDim F = Module.finrank ℝ (vectorSpan ℝ F) := rfl
      _ ≤ Module.finrank ℝ (LinearMap.range φ) := Submodule.finrank_mono hspan_le
      _ ≤ Module.finrank ℝ (ℝ × ℝ) := LinearMap.finrank_range_le φ
      _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  have hdim_eq : Convex.affineDim F + 1 = Convex.affineDim (oneDCNDPPolytope path3Graph 1) :=
    hfacet.2.2.2
  rw [affineDim_oneDCNDPPolytope_path3] at hdim_eq
  omega

end Papers.arxiv_2308_05204
