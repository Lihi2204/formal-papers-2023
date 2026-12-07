module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kanel-Belov, Rodion Zaytsev,
   "Insolvability of $x^x = a$ in elementary functions", arXiv:2312.02174 (v2),
   https://arxiv.org/abs/2312.02174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02174.ElementaryGerms
public import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
public import TauCeti.Topology.Homotopy.Path
import Mathlib.Analysis.Complex.Convex

/-!
# Loop-Word Path Perturbations, Subspace Homotopy, and Fundamental Group Conjugacy

This module establishes metric stability and homotopy conjugacy properties for `LoopWord`
evaluations under generator perturbations under standard Lean axioms:

1. **Uniform Metric Closeness**: `dist_evalLoopWord_lt` and `dist_evalLoopWord_lt_of_pos` show
   that uniformly close generator loops yield uniformly close evaluations of every `LoopWord`.
2. **Straight-Line Homotopy in Subspaces**: `segPath`, `homotopic_of_square_edges`,
   `homotopic_codRestrict_of_convex_combo`, and `homotopic_codRestrict_of_dist_lt` show that
   uniformly close loops in an open domain `U ⊆ ℂ` are conjugate in `↥U` via the straight segment
   between their basepoints.
3. **Fundamental Group Conjugacy**: `evalLoopWordIn`, `codRestrict_evalLoopWord`,
   `homotopic_evalLoopWordIn`, and `fundamentalGroup_fromPath_evalLoopWordIn` transport word
   homotopy classes across basepoint changes in `FundamentalGroup ↥U`.
-/

public section

namespace Papers.arxiv_2312_02174

open Complex Filter Metric Set Topology
open scoped unitInterval

private theorem dist_trans_lt {a b c a' b' c' : ℂ}
    {p : Path a b} {q : Path b c} {p' : Path a' b'} {q' : Path b' c'} {ε : ℝ}
    (hp : ∀ t, dist (p' t) (p t) < ε) (hq : ∀ t, dist (q' t) (q t) < ε) (t : unitInterval) :
    dist ((p'.trans q') t) ((p.trans q) t) < ε := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

private theorem dist_symm_lt {a b a' b' : ℂ} {p : Path a b} {p' : Path a' b'} {ε : ℝ}
    (hp : ∀ t, dist (p' t) (p t) < ε) (t : unitInterval) :
    dist (p'.symm t) (p.symm t) < ε := by
  rw [Path.symm_apply, Path.symm_apply]
  exact hp _

/-- Uniformly close generator loops induce uniformly close evaluations of any `LoopWord`. -/
theorem dist_evalLoopWord_lt {a₀ a₀' : ℂ} {N : ℕ}
    (α : Fin N → Path a₀ a₀) (α' : Fin N → Path a₀' a₀') {ε : ℝ}
    (ha₀ : dist a₀' a₀ < ε) (hα : ∀ i t, dist (α' i t) (α i t) < ε)
    (w : LoopWord N) (t : unitInterval) :
    dist (evalLoopWord α' w t) (evalLoopWord α w t) < ε := by
  induction w generalizing t with
  | nil =>
      simpa only [evalLoopWord_nil, Path.refl_apply] using ha₀
  | cons p w ih =>
      rcases p with ⟨i, _ | _⟩
      · rw [evalLoopWord_cons_false, evalLoopWord_cons_false]
        exact dist_trans_lt (dist_symm_lt (hα i)) ih t
      · rw [evalLoopWord_cons_true, evalLoopWord_cons_true]
        exact dist_trans_lt (hα i) ih t

/-- When `0 < N`, uniform closeness of generator loops automatically bounds the basepoint
distance and hence `dist (evalLoopWord α' w t) (evalLoopWord α w t)`. -/
theorem dist_evalLoopWord_lt_of_pos {a₀ a₀' : ℂ} {N : ℕ} (hN : 0 < N)
    (α : Fin N → Path a₀ a₀) (α' : Fin N → Path a₀' a₀') {ε : ℝ}
    (hα : ∀ i t, dist (α' i t) (α i t) < ε)
    (w : LoopWord N) (t : unitInterval) :
    dist (evalLoopWord α' w t) (evalLoopWord α w t) < ε := by
  have ha₀ : dist a₀' a₀ < ε := by
    have h0 := hα ⟨0, hN⟩ 0
    simpa only [Path.source] using h0
  exact dist_evalLoopWord_lt α α' ha₀ hα w t

/-- The straight-line path `t ↦ (1 - t) * x + t * y` in `ℂ`. -/
noncomputable def segPath (x y : ℂ) : Path x y where
  toFun t := ((1 - (t : ℝ) : ℝ) : ℂ) * x + ((t : ℝ) : ℂ) * y
  continuous_toFun :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).mul
      continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
  source' := by simp
  target' := by simp

theorem segPath_def (x y : ℂ) :
    segPath x y =
      { toFun := fun t => ((1 - (t : ℝ) : ℝ) : ℂ) * x + ((t : ℝ) : ℂ) * y
        continuous_toFun :=
          ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).mul
            continuous_const).add
            ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
        source' := by simp
        target' := by simp } := by
  rfl

@[simp]
theorem segPath_apply (x y : ℂ) (t : unitInterval) :
    segPath x y t = ((1 - (t : ℝ) : ℝ) : ℂ) * x + ((t : ℝ) : ℂ) * y := by
  rfl

/-- A continuous square whose horizontal edges are loops `γ`, `γ'` and whose vertical edges both
equal `p` yields a path homotopy `γ' ≃ p⁻¹ * γ * p` rel endpoints. -/
theorem homotopic_of_square_edges {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    {γ : Path x₀ x₀} {γ' : Path x₁ x₁} {p : Path x₀ x₁}
    (H : unitInterval × unitInterval → X) (hH : Continuous H)
    (h0 : ∀ t, H (0, t) = γ t) (h1 : ∀ t, H (1, t) = γ' t)
    (hs0 : ∀ s, H (s, 0) = p s) (hs1 : ∀ s, H (s, 1) = p s) :
    Path.Homotopic γ' (p.symm.trans (γ.trans p)) := by
  let idI : Path (0 : unitInterval) 1 :=
    { toFun := id
      continuous_toFun := continuous_id
      source' := rfl
      target' := rfl }
  let c₁ : Path ((0 : unitInterval), (0 : unitInterval)) ((1 : unitInterval), (1 : unitInterval)) :=
    ((Path.refl (0 : unitInterval)).prod idI).trans (idI.prod (Path.refl (1 : unitInterval)))
  let c₂ : Path ((0 : unitInterval), (0 : unitInterval)) ((1 : unitInterval), (1 : unitInterval)) :=
    (idI.prod (Path.refl (0 : unitInterval))).trans ((Path.refl (1 : unitInterval)).prod idI)
  let K : unitInterval × unitInterval → unitInterval × unitInterval := fun us =>
    (⟨(1 - (us.1 : ℝ)) * (c₁ us.2).1 + (us.1 : ℝ) * (c₂ us.2).1,
        ⟨by nlinarith [us.1.2.1, us.1.2.2, (c₁ us.2).1.2.1, (c₂ us.2).1.2.1],
         by nlinarith [us.1.2.1, us.1.2.2, (c₁ us.2).1.2.2, (c₂ us.2).1.2.2]⟩⟩,
     ⟨(1 - (us.1 : ℝ)) * (c₁ us.2).2 + (us.1 : ℝ) * (c₂ us.2).2,
        ⟨by nlinarith [us.1.2.1, us.1.2.2, (c₁ us.2).2.2.1, (c₂ us.2).2.2.1],
         by nlinarith [us.1.2.1, us.1.2.2, (c₁ us.2).2.2.2, (c₂ us.2).2.2.2]⟩⟩)
  have hK_cont : Continuous K :=
    Continuous.prodMk
      (Continuous.subtype_mk (by fun_prop) _)
      (Continuous.subtype_mk (by fun_prop) _)
  have hc : Path.Homotopic c₁ c₂ := by
    refine Path.homotopic_of_continuous_square K hK_cont ?_ ?_ ?_ ?_
    · intro s; dsimp only [K]; ext <;> simp
    · intro s; dsimp only [K]; ext <;> simp
    · intro u
      have h10 : c₁ 0 = ((0 : unitInterval), (0 : unitInterval)) := c₁.source
      have h20 : c₂ 0 = ((0 : unitInterval), (0 : unitInterval)) := c₂.source
      dsimp only [K]; rw [h10, h20]; ext <;> simp
    · intro u
      have h11 : c₁ 1 = ((1 : unitInterval), (1 : unitInterval)) := c₁.target
      have h21 : c₂ 1 = ((1 : unitInterval), (1 : unitInterval)) := c₂.target
      dsimp only [K]; rw [h11, h21]; ext <;> simp
  let Hmap : C(unitInterval × unitInterval, X) := ⟨H, hH⟩
  have p₀ : x₀ = H (0, 0) := p.source.symm.trans (hs0 0).symm
  have p₁ : x₁ = H (1, 1) := p.target.symm.trans (hs1 1).symm
  have hmap : Path.Homotopic ((c₁.map hH).cast p₀ p₁) ((c₂.map hH).cast p₀ p₁) := by
    apply Path.Homotopic.Quotient.exact
    rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast]
    exact congrArg (fun q => q.cast p₀ p₁) (Path.Homotopic.Quotient.eq.mpr (hc.map Hmap))
  have hc₁ : (c₁.map hH).cast p₀ p₁ = γ.trans p := by
    ext t
    dsimp only [c₁]
    rw [Path.cast_coe, Path.map_trans, Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact h0 _
    · exact hs1 _
  have hc₂ : (c₂.map hH).cast p₀ p₁ = p.trans γ' := by
    ext t
    dsimp only [c₂]
    rw [Path.cast_coe, Path.map_trans, Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hs0 _
    · exact h1 _
  rw [hc₁, hc₂] at hmap
  have h1' : Path.Homotopic (p.symm.trans (γ.trans p)) (p.symm.trans (p.trans γ')) :=
    (Path.Homotopic.refl p.symm).hcomp hmap
  have h2' : Path.Homotopic (p.symm.trans (p.trans γ')) ((p.symm.trans p).trans γ') :=
    (Path.Homotopic.trans_assoc p.symm p γ').symm
  have h3' : Path.Homotopic ((p.symm.trans p).trans γ') ((Path.refl x₁).trans γ') :=
    (Path.Homotopic.symm_trans p).hcomp (Path.Homotopic.refl γ')
  have h4' : Path.Homotopic ((Path.refl x₁).trans γ') γ' :=
    Path.Homotopic.refl_trans γ'
  exact (h1'.trans (h2'.trans (h3'.trans h4'))).symm

/-- Straight-line homotopy between two loops in `U ⊆ ℂ` yields conjugation by the basepoint
segment in `↥U`. -/
theorem homotopic_codRestrict_of_convex_combo {U : Set ℂ} (a₀ a₀' : ℂ)
    (γ : Path a₀ a₀) (γ' : Path a₀' a₀')
    (hγ : ∀ t, γ t ∈ U) (hγ' : ∀ t, γ' t ∈ U)
    (hconv : ∀ s t : unitInterval,
      ((1 - (s : ℝ) : ℝ) : ℂ) * γ t + ((s : ℝ) : ℂ) * γ' t ∈ U)
    (hp : ∀ s, segPath a₀ a₀' s ∈ U) :
    Path.Homotopic (γ'.codRestrict hγ')
      (((segPath a₀ a₀').codRestrict
        (x := ⟨a₀, γ.source ▸ hγ 0⟩) (y := ⟨a₀', γ'.source ▸ hγ' 0⟩) hp).symm.trans
        ((γ.codRestrict hγ).trans ((segPath a₀ a₀').codRestrict
          (x := ⟨a₀, γ.source ▸ hγ 0⟩) (y := ⟨a₀', γ'.source ▸ hγ' 0⟩) hp))) := by
  refine homotopic_of_square_edges
    (H := fun st =>
      ⟨((1 - (st.1 : ℝ) : ℝ) : ℂ) * γ st.2 + ((st.1 : ℝ) : ℂ) * γ' st.2, hconv st.1 st.2⟩)
    (Continuous.subtype_mk (by fun_prop) _) ?_ ?_ ?_ ?_
  · intro t; apply Subtype.ext; simp
  · intro t; apply Subtype.ext; simp
  · intro s; apply Subtype.ext; simp
  · intro s; apply Subtype.ext; simp

/-- When two loops in `U` stay within `ε` and the `ε`-balls around the first loop lie in `U`, the
straight-line segment between their basepoints lies in `U`. -/
theorem segPath_mem_of_dist_lt {U : Set ℂ} {a₀ a₀' : ℂ}
    (γ : Path a₀ a₀) (γ' : Path a₀' a₀')
    {ε : ℝ} (hdist : ∀ t, dist (γ' t) (γ t) < ε) (hball : ∀ t, Metric.ball (γ t) ε ⊆ U)
    (s : unitInterval) : segPath a₀ a₀' s ∈ U := by
  have h0 : dist (γ' 0) (γ 0) < ε := hdist 0
  rw [γ'.source, γ.source] at h0
  have hmem : segPath a₀ a₀' s ∈ Metric.ball a₀ ε := by
    rw [Metric.mem_ball, Complex.dist_eq, segPath_apply]
    have hsub : ((1 - (s : ℝ) : ℝ) : ℂ) * a₀ + ((s : ℝ) : ℂ) * a₀' - a₀ =
        ((s : ℝ) : ℂ) * (a₀' - a₀) := by push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg s.2.1, ← Complex.dist_eq]
    have hle : (s : ℝ) * dist a₀' a₀ ≤ 1 * dist a₀' a₀ :=
      mul_le_mul_of_nonneg_right s.2.2 dist_nonneg
    linarith
  exact hball 0 (by simpa only [Path.source] using hmem)

/-- Uniformly close loops in `U` whose intermediate points stay inside `U`-balls are conjugate in
`↥U` via the straight segment between their basepoints. -/
theorem homotopic_codRestrict_of_dist_lt {U : Set ℂ} {a₀ a₀' : ℂ}
    (γ : Path a₀ a₀) (γ' : Path a₀' a₀')
    (hγ : ∀ t, γ t ∈ U) (hγ' : ∀ t, γ' t ∈ U)
    {ε : ℝ} (hdist : ∀ t, dist (γ' t) (γ t) < ε) (hball : ∀ t, Metric.ball (γ t) ε ⊆ U) :
    Path.Homotopic (γ'.codRestrict hγ')
      (((segPath a₀ a₀').codRestrict
        (x := ⟨a₀, γ.source ▸ hγ 0⟩) (y := ⟨a₀', γ'.source ▸ hγ' 0⟩)
        (segPath_mem_of_dist_lt γ γ' hdist hball)).symm.trans
        ((γ.codRestrict hγ).trans
          ((segPath a₀ a₀').codRestrict
            (x := ⟨a₀, γ.source ▸ hγ 0⟩) (y := ⟨a₀', γ'.source ▸ hγ' 0⟩)
            (segPath_mem_of_dist_lt γ γ' hdist hball)))) := by
  refine homotopic_codRestrict_of_convex_combo a₀ a₀' γ γ' hγ hγ' (fun s t => ?_)
    (segPath_mem_of_dist_lt γ γ' hdist hball)
  apply hball t
  rw [Metric.mem_ball, Complex.dist_eq]
  have hsub : ((1 - (s : ℝ) : ℝ) : ℂ) * γ t + ((s : ℝ) : ℂ) * γ' t - γ t =
      ((s : ℝ) : ℂ) * (γ' t - γ t) := by push_cast; ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg s.2.1, ← Complex.dist_eq]
  have hle : (s : ℝ) * dist (γ' t) (γ t) ≤ 1 * dist (γ' t) (γ t) :=
    mul_le_mul_of_nonneg_right s.2.2 dist_nonneg
  linarith [hdist t]

/-- Evaluation of a `LoopWord` in an arbitrary topological space `X`. -/
noncomputable def evalLoopWordIn {X : Type*} [TopologicalSpace X] {x₀ : X} {N : ℕ}
    (β : Fin N → Path x₀ x₀) : LoopWord N → Path x₀ x₀
  | [] => Path.refl x₀
  | (i, true) :: w => (β i).trans (evalLoopWordIn β w)
  | (i, false) :: w => (β i).symm.trans (evalLoopWordIn β w)

@[simp]
theorem evalLoopWordIn_nil {X : Type*} [TopologicalSpace X] {x₀ : X} {N : ℕ}
    (β : Fin N → Path x₀ x₀) : evalLoopWordIn β [] = Path.refl x₀ := by rfl

@[simp]
theorem evalLoopWordIn_cons_true {X : Type*} [TopologicalSpace X] {x₀ : X} {N : ℕ}
    (β : Fin N → Path x₀ x₀) (i : Fin N) (w : LoopWord N) :
    evalLoopWordIn β ((i, true) :: w) = (β i).trans (evalLoopWordIn β w) := by rfl

@[simp]
theorem evalLoopWordIn_cons_false {X : Type*} [TopologicalSpace X] {x₀ : X} {N : ℕ}
    (β : Fin N → Path x₀ x₀) (i : Fin N) (w : LoopWord N) :
    evalLoopWordIn β ((i, false) :: w) = (β i).symm.trans (evalLoopWordIn β w) := by rfl

private theorem trans_mem_of_mem {U : Set ℂ} {a b c : ℂ} {p : Path a b} {q : Path b c}
    (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) (t : unitInterval) :
    (p.trans q) t ∈ U := by
  rw [Path.trans_apply]
  split_ifs
  · exact hp _
  · exact hq _

private theorem symm_mem_of_mem {U : Set ℂ} {a b : ℂ} {p : Path a b}
    (hp : ∀ t, p t ∈ U) (t : unitInterval) :
    p.symm t ∈ U := by
  rw [Path.symm_apply]
  exact hp _

/-- If every generator loop stays in `U`, then `evalLoopWord α w` stays in `U` for every word
`w`. -/
theorem evalLoopWord_mem_of_mem {U : Set ℂ} {a₀ : ℂ} (ha₀ : a₀ ∈ U) {N : ℕ}
    {α : Fin N → Path a₀ a₀} (hα : ∀ i t, α i t ∈ U) (w : LoopWord N) (t : unitInterval) :
    evalLoopWord α w t ∈ U := by
  induction w generalizing t with
  | nil =>
      simpa only [evalLoopWord_nil, Path.refl_apply] using ha₀
  | cons p w ih =>
      rcases p with ⟨i, _ | _⟩
      · rw [evalLoopWord_cons_false]
        exact trans_mem_of_mem (symm_mem_of_mem (hα i)) ih t
      · rw [evalLoopWord_cons_true]
        exact trans_mem_of_mem (hα i) ih t

/-- Corestricting `evalLoopWord α w` to `↥U` agrees with `evalLoopWordIn` of the corestricted
generators. -/
theorem codRestrict_evalLoopWord {U : Set ℂ} {a₀ : ℂ} (ha₀ : a₀ ∈ U) {N : ℕ}
    {α : Fin N → Path a₀ a₀} (hα : ∀ i t, α i t ∈ U) (w : LoopWord N) :
    (evalLoopWord α w).codRestrict (evalLoopWord_mem_of_mem ha₀ hα w) =
      evalLoopWordIn (x₀ := (⟨a₀, ha₀⟩ : ↥U)) (fun i => (α i).codRestrict (hα i)) w := by
  induction w with
  | nil =>
      ext t
      simp only [evalLoopWord_nil, evalLoopWordIn_nil, Path.codRestrict_coe, Path.refl_apply]
  | cons p w ih =>
      have ih_val : ∀ s : unitInterval,
          evalLoopWord α w s =
            (evalLoopWordIn (x₀ := (⟨a₀, ha₀⟩ : ↥U)) (fun i => (α i).codRestrict (hα i)) w s :
              ℂ) := by
        intro s
        rw [← ih, Path.codRestrict_coe]
      rcases p with ⟨i, _ | _⟩
      · ext t
        simp only [evalLoopWord_cons_false, evalLoopWordIn_cons_false, Path.codRestrict_coe,
          Path.trans_apply, Path.symm_apply]
        split_ifs
        · simp only [Function.comp_apply, Path.codRestrict_coe]
        · exact ih_val _
      · ext t
        simp only [evalLoopWord_cons_true, evalLoopWordIn_cons_true, Path.codRestrict_coe,
          Path.trans_apply]
        split_ifs
        · simp only [Path.codRestrict_coe]
        · exact ih_val _

private theorem homotopic_conj_symm {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    {p : Path x₀ x₁} {γ : Path x₀ x₀} {γ' : Path x₁ x₁}
    (h : Path.Homotopic γ' (p.symm.trans (γ.trans p))) :
    Path.Homotopic γ'.symm (p.symm.trans (γ.symm.trans p)) := by
  have hsymm : Path.Homotopic γ'.symm (p.symm.trans (γ.trans p)).symm := by
    apply Path.Homotopic.Quotient.exact
    rw [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm]
    exact congrArg Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.eq.mpr h)
  rw [Path.trans_symm, Path.trans_symm, Path.symm_symm] at hsymm
  exact hsymm.trans (Path.Homotopic.trans_assoc p.symm γ.symm p)

private theorem homotopic_conj_trans {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    {p : Path x₀ x₁} {u v : Path x₀ x₀} {u' v' : Path x₁ x₁}
    (hu : Path.Homotopic u' (p.symm.trans (u.trans p)))
    (hv : Path.Homotopic v' (p.symm.trans (v.trans p))) :
    Path.Homotopic (u'.trans v') (p.symm.trans ((u.trans v).trans p)) := by
  have h1 : Path.Homotopic (u'.trans v')
      ((p.symm.trans (u.trans p)).trans (p.symm.trans (v.trans p))) :=
    hu.hcomp hv
  have h2 : Path.Homotopic ((p.symm.trans (u.trans p)).trans (p.symm.trans (v.trans p)))
      (p.symm.trans ((u.trans p).trans (p.symm.trans (v.trans p)))) :=
    Path.Homotopic.trans_assoc p.symm (u.trans p) (p.symm.trans (v.trans p))
  have hmid : Path.Homotopic ((u.trans p).trans (p.symm.trans (v.trans p)))
      ((u.trans v).trans p) := by
    have a1 : Path.Homotopic ((u.trans p).trans (p.symm.trans (v.trans p)))
        (((u.trans p).trans p.symm).trans (v.trans p)) :=
      (Path.Homotopic.trans_assoc (u.trans p) p.symm (v.trans p)).symm
    have a2 : Path.Homotopic (((u.trans p).trans p.symm).trans (v.trans p))
        ((u.trans (p.trans p.symm)).trans (v.trans p)) :=
      (Path.Homotopic.trans_assoc u p p.symm).hcomp (Path.Homotopic.refl (v.trans p))
    have a3 : Path.Homotopic ((u.trans (p.trans p.symm)).trans (v.trans p))
        ((u.trans (Path.refl x₀)).trans (v.trans p)) :=
      ((Path.Homotopic.refl u).hcomp (Path.Homotopic.trans_symm p)).hcomp
        (Path.Homotopic.refl (v.trans p))
    have a4 : Path.Homotopic ((u.trans (Path.refl x₀)).trans (v.trans p))
        (u.trans (v.trans p)) :=
      (Path.Homotopic.trans_refl u).hcomp (Path.Homotopic.refl (v.trans p))
    have a5 : Path.Homotopic (u.trans (v.trans p)) ((u.trans v).trans p) :=
      (Path.Homotopic.trans_assoc u v p).symm
    exact a1.trans (a2.trans (a3.trans (a4.trans a5)))
  exact h1.trans (h2.trans ((Path.Homotopic.refl p.symm).hcomp hmid))

/-- Generator-wise conjugation in `↥U` (or any topological space `X`) extends to every
`LoopWord`. -/
theorem homotopic_evalLoopWordIn {X : Type*} [TopologicalSpace X] {x₀ x₁ : X} {N : ℕ}
    {p : Path x₀ x₁} {β : Fin N → Path x₀ x₀} {β' : Fin N → Path x₁ x₁}
    (hβ : ∀ i, Path.Homotopic (β' i) (p.symm.trans ((β i).trans p))) (w : LoopWord N) :
    Path.Homotopic (evalLoopWordIn β' w) (p.symm.trans ((evalLoopWordIn β w).trans p)) := by
  induction w with
  | nil =>
      rw [evalLoopWordIn_nil, evalLoopWordIn_nil]
      have h1 : Path.Homotopic (Path.refl x₁) (p.symm.trans p) :=
        (Path.Homotopic.symm_trans p).symm
      have h2 : Path.Homotopic (p.symm.trans p) (p.symm.trans ((Path.refl x₀).trans p)) :=
        (Path.Homotopic.refl p.symm).hcomp (Path.Homotopic.refl_trans p).symm
      exact h1.trans h2
  | cons q w ih =>
      rcases q with ⟨i, _ | _⟩
      · rw [evalLoopWordIn_cons_false, evalLoopWordIn_cons_false]
        exact homotopic_conj_trans (homotopic_conj_symm (hβ i)) ih
      · rw [evalLoopWordIn_cons_true, evalLoopWordIn_cons_true]
        exact homotopic_conj_trans (hβ i) ih

/-- In `FundamentalGroup X x₁`, the class of `evalLoopWordIn β' w` equals the basepoint-change
transport along `p` of the class of `evalLoopWordIn β w`. -/
theorem fundamentalGroup_fromPath_evalLoopWordIn {X : Type*} [TopologicalSpace X]
    {x₀ x₁ : X} {N : ℕ} {p : Path x₀ x₁} {β : Fin N → Path x₀ x₀} {β' : Fin N → Path x₁ x₁}
    (hβ : ∀ i, Path.Homotopic (β' i) (p.symm.trans ((β i).trans p))) (w : LoopWord N) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (evalLoopWordIn β' w)) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (evalLoopWordIn β w))) := by
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq.mpr (homotopic_evalLoopWordIn hβ w)]

end Papers.arxiv_2312_02174

end
