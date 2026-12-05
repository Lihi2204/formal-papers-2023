module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Agrawal, Ajay Prajapati, Abhilash
   Sahu, Tanmoy Som, "Some results on Continuous dependence of fractal functions on the
   Sierpi\'nski gasket", arXiv:2304.11866, https://arxiv.org/abs/2304.11866. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.ReadBajraktarevic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2304_11866.Gasket

/-!
# $\alpha$-Fractal Functions on the Sierpiński Gasket and Graph Attractor Theorem

Formalizes the Read–Bajraktarević fractal interpolation construction on the Sierpiński gasket
$\triangle$ from Section 2 of Agrawal–Prajapati–Sahu–Som (`arXiv:2304.11866`):

1. **Gasket space and interpolation subspace**: the compact metric space
   `Gasket v := ↥(gasketSet v)` and the closed affine subspace `interpSubspace v f` of base
   functions $b \in C(\triangle, \mathbb{R})$ satisfying $b|_{V_0} = f|_{V_0}$.
2. **IFS $\mathcal{J}$ on $\triangle \times \mathbb{R}$**: the branch maps
   $H_i(t, x) = (u_i(t), M_i(t, x))$ with $M_i(t, x) = \alpha_i x + f(u_i(t)) - \alpha_i b(t)$,
   contraction in the second variable, and vertex compatibility $M_i(p, f(p)) = f(u_i(p))$.
3. **Theorem 2.1 (`theorem_2_1`)**: unique continuous $\alpha$-fractal function
   $f_b^\alpha \in C(\triangle, \mathbb{R})$, its graph attractor characterization (unique nonempty
   compact invariant set of $\mathcal{J}$ and Hausdorff limit of Hutchinson iterates), vertex
   interpolation $f_b^\alpha|_{V_1} = f|_{V_1}$, and the functional equation
   $f_b^\alpha(t) = f(t) + \alpha_i (f_b^\alpha - b)(u_i^{-1}(t))$ on $u_i(\triangle)$.

## Main declarations

- `Papers.arxiv_2304_11866.Gasket`: subtype `↥(gasketSet v)` with compact metric instances.
- `Papers.arxiv_2304_11866.interpSubspace`:
  $\{b \in C(\triangle, \mathbb{R}) \mid b|_{V_0} = f|_{V_0}\}$.
- `Papers.arxiv_2304_11866.gasketSubMap`, `Papers.arxiv_2304_11866.rbVerticalFactor`,
  `Papers.arxiv_2304_11866.gasketIFSMap`: the IFS $\mathcal{J} = \{U, H_i : i = 1, 2, 3\}$.
- `Papers.arxiv_2304_11866.alphaFractal`: the unique $\alpha$-fractal function $f_b^\alpha$.
- `Papers.arxiv_2304_11866.alphaFractalGraph`,
  `Papers.arxiv_2304_11866.alphaFractalGraphCompacts`:
  $graph(f_b^\alpha) \subseteq \triangle \times \mathbb{R}$.
- `Papers.arxiv_2304_11866.alphaFractal_functional_eq`,
  `Papers.arxiv_2304_11866.alphaFractal_eq_on_vertexSet1`,
  `Papers.arxiv_2304_11866.existsUnique_fixedPoint_gasketIFS`,
  `Papers.arxiv_2304_11866.tendsto_iterate_gasketIFS`,
  `Papers.arxiv_2304_11866.alphaFractal_unique_of_functional_eq`,
  `Papers.arxiv_2304_11866.theorem_2_1`: Theorem 2.1 of the paper.

## Source correspondence

- Section 2 and Theorem 2.1 (`Hokaa.tex`, lines 147–167).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_11866

open Set TopologicalSpace Metric Filter
open scoped NNReal Topology

section GasketSubtypeAndSubspace

/-- The Sierpiński gasket $\triangle \subseteq \mathbb{R}^2$ viewed as a compact metric space. -/
abbrev Gasket (v : Fin 3 → Plane) := ↥(gasketSet v)

instance instNonemptyGasket (v : Fin 3 → Plane) : Nonempty (Gasket v) :=
  (nonempty_gasketSet v).to_subtype

instance instCompactSpaceGasket (v : Fin 3 → Plane) : CompactSpace (Gasket v) :=
  isCompact_iff_compactSpace.mp (isCompact_gasketSet v)

instance instCompleteSpaceGasket (v : Fin 3 → Plane) : CompleteSpace (Gasket v) :=
  (isClosed_gasketSet v).completeSpace_coe

/-- Restriction of the contraction $u_i$ to `Gasket v`. -/
noncomputable def gasketSubMap (v : Fin 3 → Plane) (i : Fin 3) (t : Gasket v) : Gasket v :=
  ⟨gasketMap v i t.1, gasketMap_mem_gasketSet v i t.2⟩

lemma gasketSubMap_def (v : Fin 3 → Plane) (i : Fin 3) (t : Gasket v) :
    gasketSubMap v i t = ⟨gasketMap v i t.1, gasketMap_mem_gasketSet v i t.2⟩ := rfl

@[simp, grind =]
lemma coe_gasketSubMap (v : Fin 3 → Plane) (i : Fin 3) (t : Gasket v) :
    (gasketSubMap v i t : Plane) = gasketMap v i t.1 := rfl

@[fun_prop]
lemma continuous_gasketSubMap (v : Fin 3 → Plane) (i : Fin 3) : Continuous (gasketSubMap v i) :=
  Continuous.subtype_mk ((continuous_gasketMap v i).comp continuous_subtype_val) _

/-- The subspace $X_f = \{b \in C(\triangle, \mathbb{R}) : b|_{V_0} = f|_{V_0}\}$ of base functions
agreeing with $f$ on the boundary vertices $V_0$. -/
def interpSubspace (v : Fin 3 → Plane) (f : C(Gasket v, ℝ)) : Set C(Gasket v, ℝ) :=
  {b : C(Gasket v, ℝ) | ∀ p : Gasket v, p.1 ∈ vertexSet0 v → b p = f p}

lemma interpSubspace_def (v : Fin 3 → Plane) (f : C(Gasket v, ℝ)) :
    interpSubspace v f = {b : C(Gasket v, ℝ) | ∀ p : Gasket v, p.1 ∈ vertexSet0 v → b p = f p} :=
  rfl

@[simp, grind =]
lemma mem_interpSubspace_iff {v : Fin 3 → Plane} {f b : C(Gasket v, ℝ)} :
    b ∈ interpSubspace v f ↔ ∀ p : Gasket v, p.1 ∈ vertexSet0 v → b p = f p :=
  Iff.rfl

lemma self_mem_interpSubspace (v : Fin 3 → Plane) (f : C(Gasket v, ℝ)) :
    f ∈ interpSubspace v f := fun _ _ ↦ rfl

private lemma continuous_eval_gasket (v : Fin 3 → Plane) (p : Gasket v) :
    Continuous (fun g : C(Gasket v, ℝ) ↦ g p) :=
  Metric.continuous_iff.mpr fun _ ε hε ↦
    ⟨ε, hε, fun g hg ↦ (ContinuousMap.dist_apply_le_dist (f := g) p).trans_lt hg⟩

/-- Closedness of $X_f$ in $C(\triangle, \mathbb{R})$. -/
theorem isClosed_interpSubspace (v : Fin 3 → Plane) (f : C(Gasket v, ℝ)) :
    IsClosed (interpSubspace v f) := by
  have heq : interpSubspace v f =
      ⋂ p ∈ {q : Gasket v | q.1 ∈ vertexSet0 v}, {b : C(Gasket v, ℝ) | b p = f p} := by
    ext b; simp [interpSubspace]
  rw [heq]
  exact isClosed_biInter fun p _ ↦ isClosed_eq (continuous_eval_gasket v p) continuous_const

/-- For $b \in C(\triangle, \mathbb{R})$, the vertical IFS map
$M_i(t, x) = \alpha_i x + f(u_i(t)) - \alpha_i b(t)$ on $\triangle \times \mathbb{R}$. -/
noncomputable def rbVerticalFactor (v : Fin 3 → Plane) (f b : C(Gasket v, ℝ))
    (α : Fin 3 → ℝ) (i : Fin 3) (t : Gasket v) (x : ℝ) : ℝ :=
  α i * x + f (gasketSubMap v i t) - α i * b t

lemma rbVerticalFactor_def (v : Fin 3 → Plane) (f b : C(Gasket v, ℝ)) (α : Fin 3 → ℝ)
    (i : Fin 3) (t : Gasket v) (x : ℝ) :
    rbVerticalFactor v f b α i t x = α i * x + f (gasketSubMap v i t) - α i * b t := rfl

@[simp, grind =]
lemma rbVerticalFactor_apply (v : Fin 3 → Plane) (f b : C(Gasket v, ℝ)) (α : Fin 3 → ℝ)
    (i : Fin 3) (t : Gasket v) (x : ℝ) :
    rbVerticalFactor v f b α i t x = α i * x + f (gasketSubMap v i t) - α i * b t := rfl

@[fun_prop]
lemma continuous_rbVerticalFactor (v : Fin 3 → Plane) (f b : C(Gasket v, ℝ)) (α : Fin 3 → ℝ)
    (i : Fin 3) : Continuous (fun p : Gasket v × ℝ ↦ rbVerticalFactor v f b α i p.1 p.2) := by
  simp only [rbVerticalFactor_def]
  fun_prop

/-- Contraction of $M_i(t, \cdot)$ in the second variable:
$|M_i(t, x) - M_i(t, x')| \le \|\alpha\|_\infty |x - x'|$. -/
theorem dist_rbVerticalFactor_le (v : Fin 3 → Plane) (f b : C(Gasket v, ℝ)) (α : Fin 3 → ℝ)
    (i : Fin 3) (t : Gasket v) (x x' : ℝ) :
    dist (rbVerticalFactor v f b α i t x) (rbVerticalFactor v f b α i t x') ≤ ‖α‖ * dist x x' := by
  rw [rbVerticalFactor_apply, rbVerticalFactor_apply, Real.dist_eq, Real.dist_eq]
  have hsub :
      (α i * x + f (gasketSubMap v i t) - α i * b t) -
        (α i * x' + f (gasketSubMap v i t) - α i * b t) = α i * (x - x') := by ring
  rw [hsub, abs_mul]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm α i) (abs_nonneg _)

/-- Boundary matching $M_i(p, f(p)) = f(u_i(p))$ for $p \in V_0$ when $b \in X_f$. -/
theorem rbVerticalFactor_vertex {v : Fin 3 → Plane} {f b : C(Gasket v, ℝ)}
    (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) (i : Fin 3) {p : Gasket v}
    (hp : p.1 ∈ vertexSet0 v) :
    rbVerticalFactor v f b α i p (f p) = f (gasketSubMap v i p) := by
  rw [rbVerticalFactor_apply, hb p hp]
  ring

/-- The IFS branch map $H_i(t, x) = (u_i(t), M_i(t, x))$ on $U = \triangle \times \mathbb{R}$. -/
noncomputable def gasketIFSMap (v : Fin 3 → Plane) (f b : C(Gasket v, ℝ)) (α : Fin 3 → ℝ)
    (i : Fin 3) (p : Gasket v × ℝ) : Gasket v × ℝ :=
  (gasketSubMap v i p.1, rbVerticalFactor v f b α i p.1 p.2)

lemma gasketIFSMap_def (v : Fin 3 → Plane) (f b : C(Gasket v, ℝ)) (α : Fin 3 → ℝ)
    (i : Fin 3) (p : Gasket v × ℝ) :
    gasketIFSMap v f b α i p = (gasketSubMap v i p.1, rbVerticalFactor v f b α i p.1 p.2) := rfl

@[simp, grind =]
lemma gasketIFSMap_apply (v : Fin 3 → Plane) (f b : C(Gasket v, ℝ)) (α : Fin 3 → ℝ)
    (i : Fin 3) (p : Gasket v × ℝ) :
    gasketIFSMap v f b α i p = (gasketSubMap v i p.1, rbVerticalFactor v f b α i p.1 p.2) := rfl

@[fun_prop]
lemma continuous_gasketIFSMap (v : Fin 3 → Plane) (f b : C(Gasket v, ℝ)) (α : Fin 3 → ℝ)
    (i : Fin 3) : Continuous (gasketIFSMap v f b α i) := by
  rw [funext (gasketIFSMap_def v f b α i)]
  exact (continuous_gasketSubMap v i).fst'.prodMk (continuous_rbVerticalFactor v f b α i)

end GasketSubtypeAndSubspace

section RBCompatibilityBridge

/-- Extension of a continuous function on `Gasket v` by zero outside `gasketSet v`. -/
noncomputable def extendGasketFun (v : Fin 3 → Plane) (g : C(Gasket v, ℝ)) (t : Plane) : ℝ := by
  classical exact if ht : t ∈ gasketSet v then g ⟨t, ht⟩ else 0

lemma extendGasketFun_of_mem {v : Fin 3 → Plane} (g : C(Gasket v, ℝ)) {t : Plane}
    (ht : t ∈ gasketSet v) : extendGasketFun v g t = g ⟨t, ht⟩ := by
  classical simp [extendGasketFun, ht]

private lemma continuousOn_extendGasketFun (v : Fin 3 → Plane) (g : C(Gasket v, ℝ)) :
    ContinuousOn (extendGasketFun v g) (gasketSet v) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (gasketSet v).domRestrict (extendGasketFun v g) = g :=
    funext fun t ↦ extendGasketFun_of_mem g t.2
  exact heq ▸ g.continuous

/-- Read–Bajraktarević perturbation map $Q_i(t) = f(u_i(t)) - \alpha_i b(t)$ on `Plane`. -/
noncomputable def rbGasketPerturb (v : Fin 3 → Plane) (f b : C(Gasket v, ℝ))
    (α : Fin 3 → ℝ) (i : Fin 3) (t : Plane) : ℝ :=
  extendGasketFun v f (gasketMap v i t) - α i * extendGasketFun v b t

private lemma rbGasketPerturb_of_mem {v : Fin 3 → Plane} (f b : C(Gasket v, ℝ)) (α : Fin 3 → ℝ)
    (i : Fin 3) {t : Plane} (ht : t ∈ gasketSet v) :
    rbGasketPerturb v f b α i t = f (gasketSubMap v i ⟨t, ht⟩) - α i * b ⟨t, ht⟩ := by
  rw [rbGasketPerturb, extendGasketFun_of_mem f (gasketMap_mem_gasketSet v i ht),
    extendGasketFun_of_mem b ht]
  rfl

private lemma gasketInvMap_mem_vertexSet0_of_inter {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    {i : Fin 3} {x : Plane} (hxV : x ∈ vertexSet0 v)
    (hxi : x ∈ gasketMap v i '' gasketSet v) :
    gasketInvMap v i x ∈ vertexSet0 v := by
  rcases hxV with ⟨k, rfl⟩
  by_cases hik : i = k
  · subst hik
    rw [← gasketMap_vertex_self v i, gasketInvMap_gasketMap]
    exact vertex_mem_vertexSet0 v i
  · have hxk : v k ∈ gasketMap v k '' gasketSet v :=
      ⟨v k, vertex_mem_gasketSet v k, gasketMap_vertex_self v k⟩
    have hinter : v k ∈ gasketMap v i '' gasketSet v ∩ gasketMap v k '' gasketSet v := ⟨hxi, hxk⟩
    rw [gasketMap_image_inter_eq hv hik, mem_singleton_iff] at hinter
    rw [hinter, gasketInvMap_gasketMap]
    exact vertex_mem_vertexSet0 v k

/-- Read–Bajraktarević compatibility of the Sierpiński gasket IFS data. -/
theorem isRBCompatible_gasket {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    {f b : C(Gasket v, ℝ)} (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) :
    Dynamics.IsRBCompatible (gasketSet v) (gasketMap v) (gasketInvMap v) (vertexSet0 v)
      (extendGasketFun v f) α (rbGasketPerturb v f b α) := by
  rw [Dynamics.isRBCompatible_iff]
  refine ⟨nonempty_gasketSet v, isCompact_gasketSet v, vertexSet0_subset_gasketSet v,
    ⟨extendGasketFun v f, continuousOn_extendGasketFun v f, fun _ _ ↦ rfl⟩,
    iUnion_gasketMap_gasketSet v,
    fun i ↦ (continuous_gasketMap v i).continuousOn,
    fun i ↦ (continuous_gasketInvMap v i).continuousOn,
    fun i u _ ↦ gasketInvMap_gasketMap v i u,
    fun i ↦ ?_,
    fun g hg i j x hi hj ↦ ?_,
    fun g hg i p hp hi ↦ ?_⟩
  · have hcomp : ContinuousOn (fun t ↦ extendGasketFun v f (gasketMap v i t)) (gasketSet v) :=
      (continuousOn_extendGasketFun v f).comp (continuous_gasketMap v i).continuousOn
        (fun t ht ↦ gasketMap_mem_gasketSet v i ht)
    exact hcomp.sub ((continuousOn_extendGasketFun v b).const_smul (α i))
  · rcases eq_or_ne i j with rfl | hij
    · rfl
    · have hinter : x ∈ gasketMap v i '' gasketSet v ∩ gasketMap v j '' gasketSet v := ⟨hi, hj⟩
      rw [gasketMap_image_inter_eq hv hij, mem_singleton_iff] at hinter
      have hinv_i : gasketInvMap v i x = v j := by rw [hinter, gasketInvMap_gasketMap]
      have hinv_j : gasketInvMap v j x = v i := by
        rw [hinter, gasketMap_vertex_comm v i j, gasketInvMap_gasketMap]
      have hbranch_i : Dynamics.rbBranch (gasketInvMap v i) (α i) (rbGasketPerturb v f b α i) g x =
          extendGasketFun v f x := by
        simp only [Dynamics.rbBranch_apply, Dynamics.rbVerticalMap_apply, smul_eq_mul,
          rbGasketPerturb, hinv_i, hg (v j) (vertex_mem_vertexSet0 v j), ← hinter]
        have hvj : v j ∈ gasketSet v := vertex_mem_gasketSet v j
        rw [extendGasketFun_of_mem f hvj, extendGasketFun_of_mem b hvj,
          hb ⟨v j, hvj⟩ (vertex_mem_vertexSet0 v j)]
        ring
      have hbranch_j : Dynamics.rbBranch (gasketInvMap v j) (α j) (rbGasketPerturb v f b α j) g x =
          extendGasketFun v f x := by
        simp only [Dynamics.rbBranch_apply, Dynamics.rbVerticalMap_apply, smul_eq_mul,
          rbGasketPerturb, hinv_j, hg (v i) (vertex_mem_vertexSet0 v i)]
        have hvi : v i ∈ gasketSet v := vertex_mem_gasketSet v i
        rw [extendGasketFun_of_mem f hvi, extendGasketFun_of_mem b hvi,
          hb ⟨v i, hvi⟩ (vertex_mem_vertexSet0 v i), ← gasketMap_vertex_comm v i j, ← hinter]
        ring
      exact hbranch_i.trans hbranch_j.symm
  · have hinvV : gasketInvMap v i p ∈ vertexSet0 v := gasketInvMap_mem_vertexSet0_of_inter hv hp hi
    have hinvG : gasketInvMap v i p ∈ gasketSet v := vertexSet0_subset_gasketSet v hinvV
    simp only [Dynamics.rbBranch_apply, Dynamics.rbVerticalMap_apply, smul_eq_mul,
      rbGasketPerturb, hg _ hinvV, gasketMap_gasketInvMap]
    rw [extendGasketFun_of_mem f hinvG, extendGasketFun_of_mem b hinvG, hb ⟨_, hinvG⟩ hinvV]
    ring

/-- Vertical contractivity `Dynamics.IsRBVerticallyContractive α` is equivalent to `‖α‖ < 1`. -/
theorem isRBVerticallyContractive_iff_norm_lt_one {α : Fin 3 → ℝ} :
    Dynamics.IsRBVerticallyContractive α ↔ ‖α‖ < 1 := by
  rw [Dynamics.isRBVerticallyContractive_iff, pi_norm_lt_iff zero_lt_one]
  simp only [Real.norm_eq_abs]

end RBCompatibilityBridge

section AlphaFractalAndTheorem21

/-- The $\alpha$-fractal function $f_b^\alpha \in C(\triangle, \mathbb{R})$ associated with
$f \in C(\triangle, \mathbb{R})$, base function $b \in X_f$, and scale vector
$\alpha \in \mathbb{R}^3$ with $|\alpha|_\infty < 1$. -/
noncomputable def alphaFractal {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1) :
    C(Gasket v, ℝ) where
  toFun t := (isRBCompatible_gasket (f := f) (b := b) hv hb α).fif
    (isRBVerticallyContractive_iff_norm_lt_one.mpr hα) t.1
  continuous_toFun :=
    continuousOn_iff_continuous_domRestrict.mp
      ((isRBCompatible_gasket (f := f) (b := b) hv hb α).continuousOn_fif
        (isRBVerticallyContractive_iff_norm_lt_one.mpr hα))

lemma alphaFractal_apply {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1)
    (t : Gasket v) :
    alphaFractal hv f b hb α hα t =
      (isRBCompatible_gasket hv hb α).fif
        (isRBVerticallyContractive_iff_norm_lt_one.mpr hα) t.1 := rfl

/-- Boundary interpolation $f_b^\alpha(p) = f(p)$ for all $p \in V_0$. -/
theorem alphaFractal_vertex0 {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1)
    {p : Gasket v} (hp : p.1 ∈ vertexSet0 v) :
    alphaFractal hv f b hb α hα p = f p := by
  rw [alphaFractal_apply,
    (isRBCompatible_gasket hv hb α).fif_interp
      (isRBVerticallyContractive_iff_norm_lt_one.mpr hα) hp,
    extendGasketFun_of_mem f p.2]

/-- Domain-map functional equation:
$f_b^\alpha(u_i(s)) = f(u_i(s)) + \alpha_i (f_b^\alpha(s) - b(s))$ for all $s \in \triangle$. -/
theorem alphaFractal_gasketSubMap {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1)
    (i : Fin 3) (s : Gasket v) :
    alphaFractal hv f b hb α hα (gasketSubMap v i s) =
      f (gasketSubMap v i s) + α i * (alphaFractal hv f b hb α hα s - b s) := by
  have heq := (isRBCompatible_gasket hv hb α).fif_domainMap_eq
    (isRBVerticallyContractive_iff_norm_lt_one.mpr hα) i s.2
  rw [alphaFractal_apply, coe_gasketSubMap, heq, smul_eq_mul, rbGasketPerturb_of_mem f b α i s.2,
    alphaFractal_apply]
  ring

/-- Functional equation (1) of Theorem 2.1: for all $i \in \mathrm{Fin}\,3$ and
$t \in u_i(\triangle)$, $f_b^\alpha(t) = f(t) + \alpha_i (f_b^\alpha - b)(u_i^{-1}(t))$. -/
theorem alphaFractal_functional_eq {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1)
    (i : Fin 3) {t : Gasket v} (ht : t.1 ∈ gasketMap v i '' gasketSet v) :
    alphaFractal hv f b hb α hα t =
      f t + α i *
        (alphaFractal hv f b hb α hα ⟨gasketInvMap v i t.1, gasketInvMap_mem_gasketSet ht⟩ -
          b ⟨gasketInvMap v i t.1, gasketInvMap_mem_gasketSet ht⟩) := by
  let s : Gasket v := ⟨gasketInvMap v i t.1, gasketInvMap_mem_gasketSet ht⟩
  have hst : gasketSubMap v i s = t := by
    ext
    simp only [coe_gasketSubMap, s, gasketMap_gasketInvMap]
  simpa only [hst] using alphaFractal_gasketSubMap hv f b hb α hα i s

/-- Level-1 vertex interpolation from Theorem 2.1: $f_b^\alpha|_{V_1} = f|_{V_1}$. -/
theorem alphaFractal_eq_on_vertexSet1 {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1)
    {p : Gasket v} (hp : p.1 ∈ vertexSet1 v) :
    alphaFractal hv f b hb α hα p = f p := by
  rw [vertexSet1_eq_iUnion_gasketMap] at hp
  rcases mem_iUnion.mp hp with ⟨i, q, hq, hqp⟩
  let qG : Gasket v := ⟨q, vertexSet0_subset_gasketSet v hq⟩
  have hsub : gasketSubMap v i qG = p := Subtype.ext hqp
  rw [← hsub, alphaFractal_gasketSubMap, alphaFractal_vertex0 hv f b hb α hα hq, hb qG hq]
  ring

/-- The graph $graph(f_b^\alpha) = \{(t, f_b^\alpha(t)) \mid t \in \triangle\} \subseteq
\triangle \times \mathbb{R}$. -/
noncomputable def alphaFractalGraph {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1) :
    Set (Gasket v × ℝ) :=
  (fun t : Gasket v ↦ (t, alphaFractal hv f b hb α hα t)) '' univ

lemma alphaFractalGraph_def {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1) :
    alphaFractalGraph hv f b hb α hα =
      (fun t : Gasket v ↦ (t, alphaFractal hv f b hb α hα t)) '' univ := rfl

@[simp, grind =]
lemma mem_alphaFractalGraph_iff {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    {f b : C(Gasket v, ℝ)} {hb : b ∈ interpSubspace v f} {α : Fin 3 → ℝ} {hα : ‖α‖ < 1}
    {p : Gasket v × ℝ} :
    p ∈ alphaFractalGraph hv f b hb α hα ↔
      p.2 = alphaFractal hv f b hb α hα p.1 := by
  simp only [alphaFractalGraph_def, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨t, rfl⟩; rfl
  · intro h; exact ⟨p.1, Prod.ext rfl h.symm⟩

theorem isCompact_alphaFractalGraph {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1) :
    IsCompact (alphaFractalGraph hv f b hb α hα) :=
  isCompact_univ.image (continuous_id.prodMk (alphaFractal hv f b hb α hα).continuous)

theorem nonempty_alphaFractalGraph {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1) :
    (alphaFractalGraph hv f b hb α hα).Nonempty :=
  univ_nonempty.image _

/-- Compact graph $graph(f_b^\alpha)$ bundled in
`TopologicalSpace.NonemptyCompacts (Gasket v × ℝ)`. -/
noncomputable def alphaFractalGraphCompacts {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1) :
    NonemptyCompacts (Gasket v × ℝ) :=
  ⟨⟨alphaFractalGraph hv f b hb α hα, isCompact_alphaFractalGraph hv f b hb α hα⟩,
    nonempty_alphaFractalGraph hv f b hb α hα⟩

@[simp, norm_cast, grind =]
lemma coe_alphaFractalGraphCompacts {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1) :
    (alphaFractalGraphCompacts hv f b hb α hα : Set (Gasket v × ℝ)) =
      alphaFractalGraph hv f b hb α hα := rfl

/-- Self-similarity of $graph(f_b^\alpha)$ under $\mathcal{J}$:
$\bigcup_{i=1}^3 H_i(graph(f_b^\alpha)) = graph(f_b^\alpha)$. -/
theorem iUnion_gasketIFSMap_alphaFractalGraph_eq {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1) :
    (⋃ i : Fin 3, gasketIFSMap v f b α i '' alphaFractalGraph hv f b hb α hα) =
      alphaFractalGraph hv f b hb α hα := by
  ext ⟨t, x⟩
  simp only [mem_iUnion, mem_image, mem_alphaFractalGraph_iff]
  constructor
  · rintro ⟨i, ⟨s, y⟩, hsy, hHi⟩
    simp only [gasketIFSMap_apply, Prod.mk.injEq] at hHi
    rcases hHi with ⟨hst, rfl⟩
    dsimp at hsy ⊢
    rw [← hst, alphaFractal_gasketSubMap, hsy]
    ring
  · intro htx
    have ht_union : t.1 ∈ ⋃ i : Fin 3, gasketMap v i '' gasketSet v :=
      (iUnion_gasketMap_gasketSet v).symm ▸ t.2
    obtain ⟨i, s₀, hs₀, hts₀⟩ := mem_iUnion.mp ht_union
    let s : Gasket v := ⟨s₀, hs₀⟩
    have hsub : gasketSubMap v i s = t := Subtype.ext hts₀
    refine ⟨i, (s, alphaFractal hv f b hb α hα s), rfl, ?_⟩
    rw [gasketIFSMap_apply]
    refine Prod.ext hsub ?_
    dsimp at htx ⊢
    rw [htx, ← hsub, alphaFractal_gasketSubMap]
    ring

private noncomputable def projGasketCompacts {v : Fin 3 → Plane}
    (B : NonemptyCompacts (Gasket v × ℝ)) : NonemptyCompacts Plane :=
  (B.map Prod.fst continuous_fst).map Subtype.val continuous_subtype_val

private lemma fst_val_image_hutchinsonOp {v : Fin 3 → Plane} (f b : C(Gasket v, ℝ)) (α : Fin 3 → ℝ)
    (B : NonemptyCompacts (Gasket v × ℝ)) :
    projGasketCompacts
        (Dynamics.hutchinsonOp (gasketIFSMap v f b α) (continuous_gasketIFSMap v f b α) B) =
      Dynamics.hutchinsonOp (gasketMap v) (continuous_gasketMap v) (projGasketCompacts B) := by
  ext x
  simp only [projGasketCompacts, NonemptyCompacts.coe_map, Dynamics.coe_hutchinsonOp, mem_image,
    mem_iUnion]
  constructor
  · rintro ⟨t, ⟨⟨t', y⟩, ⟨i, ⟨s, z⟩, hszB, hHi⟩, hfst⟩, hxt⟩
    simp only [gasketIFSMap_apply, Prod.mk.injEq] at hHi
    refine ⟨i, s.1, ⟨s, ⟨(s, z), hszB, rfl⟩, rfl⟩, ?_⟩
    rw [← hxt, ← hfst, ← hHi.1, coe_gasketSubMap]
  · rintro ⟨i, _, ⟨s, ⟨⟨s', z⟩, hszB, hs'⟩, rfl⟩, rfl⟩
    dsimp at hs'
    subst hs'
    refine ⟨gasketSubMap v i s', ⟨gasketIFSMap v f b α i (s', z),
      ⟨i, (s', z), hszB, rfl⟩, rfl⟩, rfl⟩

private lemma fst_image_eq_univ_of_gasketIFS_fixedPt {v : Fin 3 → Plane} (f b : C(Gasket v, ℝ))
    (α : Fin 3 → ℝ) {K : NonemptyCompacts (Gasket v × ℝ)}
    (hK : Dynamics.hutchinsonOp (gasketIFSMap v f b α) (continuous_gasketIFSMap v f b α) K = K) :
    Prod.fst '' (K : Set (Gasket v × ℝ)) = univ := by
  have hP_fix :
      (⋃ i : Fin 3, gasketMap v i '' (projGasketCompacts K : Set Plane)) =
        (projGasketCompacts K : Set Plane) := by
    have hstep := fst_val_image_hutchinsonOp f b α K
    rw [hK] at hstep
    simpa only [Dynamics.coe_hutchinsonOp] using (congr_arg SetLike.coe hstep).symm
  have hP_eq : projGasketCompacts K = gasketCompacts v := by
    simpa only [gasketCompacts_def, Dynamics.IsHyperbolicIFSWith.attractor_eq] using
      Dynamics.eq_attractor_of_iUnion_image_eq (isHyperbolicIFS_gasketMap v) hP_fix
  have hP_set : (projGasketCompacts K : Set Plane) = gasketSet v := congr_arg SetLike.coe hP_eq
  ext t
  simp only [mem_univ, iff_true]
  have htP : t.1 ∈ (projGasketCompacts K : Set Plane) := by
    rw [hP_set]
    exact t.2
  simp only [projGasketCompacts, NonemptyCompacts.coe_map, mem_image] at htP
  rcases htP with ⟨s, hs, hst⟩
  have hst' : s = t := Subtype.ext hst
  rwa [← hst']

/-- Unique fixed point characterization of Theorem 2.1: $graph(f_b^\alpha)$ is the unique
nonempty compact invariant subset of $U = \triangle \times \mathbb{R}$ for the IFS
$\mathcal{J} = \{U, H_i : i = 1, 2, 3\}$. -/
theorem existsUnique_fixedPoint_gasketIFS {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1) :
    ∃! K : NonemptyCompacts (Gasket v × ℝ),
      Dynamics.hutchinsonOp (gasketIFSMap v f b α) (continuous_gasketIFSMap v f b α) K = K := by
  let G := alphaFractalGraphCompacts hv f b hb α hα
  have hG_fix :
      Dynamics.hutchinsonOp (gasketIFSMap v f b α) (continuous_gasketIFSMap v f b α) G = G :=
    NonemptyCompacts.ext (iUnion_gasketIFSMap_alphaFractalGraph_eq hv f b hb α hα)
  refine ⟨G, hG_fix, fun K hK ↦ ?_⟩
  let φ : Gasket v × ℝ → ℝ := fun p ↦ |p.2 - alphaFractal hv f b hb α hα p.1|
  have hφ_cont : Continuous φ :=
    (continuous_snd.sub ((alphaFractal hv f b hb α hα).continuous.comp continuous_fst)).abs
  obtain ⟨p₀, hp₀K, hp₀_max⟩ := K.isCompact.exists_isMaxOn K.nonempty hφ_cont.continuousOn
  have hM_le : φ p₀ ≤ ‖α‖ * φ p₀ := by
    have hK_set : (⋃ i : Fin 3, gasketIFSMap v f b α i '' (K : Set (Gasket v × ℝ))) =
        (K : Set (Gasket v × ℝ)) := congr_arg SetLike.coe hK
    have hp₀_u : p₀ ∈ ⋃ i : Fin 3, gasketIFSMap v f b α i '' (K : Set (Gasket v × ℝ)) :=
      hK_set.symm ▸ hp₀K
    rcases mem_iUnion.mp hp₀_u with ⟨i, q, hqK, hqp₀⟩
    have hstep : φ (gasketIFSMap v f b α i q) ≤ ‖α‖ * φ q := by
      simp only [φ, gasketIFSMap_apply, rbVerticalFactor_apply, alphaFractal_gasketSubMap]
      have hdiff :
          (α i * q.2 + f (gasketSubMap v i q.1) - α i * b q.1) -
            (f (gasketSubMap v i q.1) + α i * (alphaFractal hv f b hb α hα q.1 - b q.1)) =
            α i * (q.2 - alphaFractal hv f b hb α hα q.1) := by ring
      rw [hdiff, abs_mul]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm α i) (abs_nonneg _)
    calc φ p₀ = φ (gasketIFSMap v f b α i q) := by rw [hqp₀]
      _ ≤ ‖α‖ * φ q := hstep
      _ ≤ ‖α‖ * φ p₀ := mul_le_mul_of_nonneg_left (hp₀_max hqK) (norm_nonneg α)
  have hM0 : φ p₀ = 0 := by nlinarith [abs_nonneg (p₀.2 - alphaFractal hv f b hb α hα p₀.1)]
  have hgraph_eq : ∀ p ∈ (K : Set (Gasket v × ℝ)), p.2 = alphaFractal hv f b hb α hα p.1 := by
    intro p hpK
    have hle : φ p ≤ 0 := hM0 ▸ hp₀_max hpK
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  have hfst_eq : Prod.fst '' (K : Set (Gasket v × ℝ)) = univ :=
    fst_image_eq_univ_of_gasketIFS_fixedPt f b α hK
  refine NonemptyCompacts.ext ?_
  ext ⟨t, x⟩
  rw [coe_alphaFractalGraphCompacts, mem_alphaFractalGraph_iff]
  refine ⟨fun htx ↦ hgraph_eq (t, x) htx, fun htx ↦ ?_⟩
  have ht_fst : t ∈ Prod.fst '' (K : Set (Gasket v × ℝ)) := hfst_eq ▸ mem_univ t
  rcases ht_fst with ⟨⟨s, y⟩, hsyK, rfl⟩
  dsimp only at htx ⊢
  have hy_eq : y = alphaFractal hv f b hb α hα s := hgraph_eq (s, y) hsyK
  rwa [htx, ← hy_eq]

/-- Attractor convergence of Theorem 2.1: for every nonempty compact initial set
$K_0 \in \mathcal{K}(\triangle \times \mathbb{R})$, the Hutchinson iterates
$\mathcal{H}_{\mathcal{J}}^n(K_0)$ converge in the Hausdorff metric to $graph(f_b^\alpha)$. -/
theorem tendsto_iterate_gasketIFS {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1)
    (K₀ : NonemptyCompacts (Gasket v × ℝ)) :
    Tendsto
      (fun n ↦ (Dynamics.hutchinsonOp (gasketIFSMap v f b α)
        (continuous_gasketIFSMap v f b α))^[n] K₀)
      atTop (𝓝 (alphaFractalGraphCompacts hv f b hb α hα)) := by
  let H := Dynamics.hutchinsonOp (gasketIFSMap v f b α) (continuous_gasketIFSMap v f b α)
  let G := alphaFractalGraphCompacts hv f b hb α hα
  let K : ℕ → NonemptyCompacts (Gasket v × ℝ) := fun n ↦ H^[n] K₀
  have hπ₁_iter : ∀ n : ℕ,
      projGasketCompacts (K n) =
        (Dynamics.hutchinsonOp (gasketMap v) (continuous_gasketMap v))^[n]
          (projGasketCompacts K₀) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only [K]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        fst_val_image_hutchinsonOp f b α (H^[n] K₀), ← ih]
  have hπ₁_tend :
      Tendsto (fun n ↦ projGasketCompacts (K n)) atTop (𝓝 (gasketCompacts v)) := by
    simp_rw [hπ₁_iter]
    simpa only [gasketCompacts_def, Dynamics.IsHyperbolicIFSWith.attractor_eq] using
      Dynamics.tendsto_iterate_hutchinsonOp (isHyperbolicIFS_gasketMap v)
        (projGasketCompacts K₀)
  let M : ℕ → ℝ := fun n ↦
    sSup ((fun p : Gasket v × ℝ ↦ |p.2 - alphaFractal hv f b hb α hα p.1|) '' (K n : Set _))
  have hφ_cont : Continuous (fun p : Gasket v × ℝ ↦ |p.2 - alphaFractal hv f b hb α hα p.1|) :=
    (continuous_snd.sub ((alphaFractal hv f b hb α hα).continuous.comp continuous_fst)).abs
  have hM_nonneg : ∀ n : ℕ, 0 ≤ M n := fun n ↦ by
    obtain ⟨p, hp⟩ := (K n).nonempty
    exact le_csSup ((K n).isCompact.image hφ_cont).bddAbove ⟨p, hp, rfl⟩ |>.trans' (abs_nonneg _)
  have hM_step : ∀ n : ℕ, M (n + 1) ≤ ‖α‖ * M n := by
    intro n
    have himg_ne :
        ((fun p : Gasket v × ℝ ↦ |p.2 - alphaFractal hv f b hb α hα p.1|) ''
          (K (n + 1) : Set _)).Nonempty :=
      (K (n + 1)).nonempty.image _
    refine csSup_le himg_ne ?_
    rintro _ ⟨p, hpK, rfl⟩
    have hp_u : p ∈ ⋃ i : Fin 3, gasketIFSMap v f b α i '' (K n : Set _) := by
      simpa only [K, Function.iterate_succ_apply', H, Dynamics.coe_hutchinsonOp] using hpK
    rcases mem_iUnion.mp hp_u with ⟨i, q, hqK, rfl⟩
    have hq_le : |q.2 - alphaFractal hv f b hb α hα q.1| ≤ M n :=
      le_csSup ((K n).isCompact.image hφ_cont).bddAbove ⟨q, hqK, rfl⟩
    simp only [gasketIFSMap_apply, rbVerticalFactor_apply, alphaFractal_gasketSubMap]
    have hdiff :
        (α i * q.2 + f (gasketSubMap v i q.1) - α i * b q.1) -
          (f (gasketSubMap v i q.1) + α i * (alphaFractal hv f b hb α hα q.1 - b q.1)) =
          α i * (q.2 - alphaFractal hv f b hb α hα q.1) := by ring
    rw [hdiff, abs_mul]
    exact (mul_le_mul_of_nonneg_right (norm_le_pi_norm α i) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hq_le (norm_nonneg α))
  have hM_bound : ∀ n : ℕ, M n ≤ ‖α‖ ^ n * M 0 := by
    intro n
    induction n with
    | zero => simp only [pow_zero, one_mul, le_rfl]
    | succ n ih =>
      calc M (n + 1) ≤ ‖α‖ * M n := hM_step n
        _ ≤ ‖α‖ * (‖α‖ ^ n * M 0) := mul_le_mul_of_nonneg_left ih (norm_nonneg α)
        _ = ‖α‖ ^ (n + 1) * M 0 := by ring
  have hM_tend : Tendsto M atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ‖α‖ ^ n * M 0) atTop (𝓝 (0 * M 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg α) hα).mul_const (M 0)
    rw [zero_mul] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 hM_nonneg hM_bound
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2_pos : 0 < ε / 2 := half_pos hε
  have huc := CompactSpace.uniformContinuous_of_continuous (alphaFractal hv f b hb α hα).continuous
  rcases Metric.uniformContinuous_iff.mp huc (ε / 4) (by linarith) with ⟨δ, hδ_pos, hδ⟩
  let η : ℝ := min (ε / 2) δ
  have hη_pos : 0 < η := lt_min hε2_pos hδ_pos
  have h_ev1 : ∀ᶠ n in atTop, dist (projGasketCompacts (K n)) (gasketCompacts v) < η :=
    Metric.tendsto_nhds.mp hπ₁_tend η hη_pos
  have h_ev2 : ∀ᶠ n in atTop, M n < ε / 4 := by
    filter_upwards [Metric.tendsto_nhds.mp hM_tend (ε / 4) (by linarith)] with n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hM_nonneg n)] at hn
  filter_upwards [h_ev1, h_ev2] with n hdist_base hMn
  change dist (K n) G < ε
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  have hle : hausdorffDist (K n : Set (Gasket v × ℝ)) (G : Set (Gasket v × ℝ)) ≤ ε / 2 := by
    refine hausdorffDist_le_of_mem_dist hε2_pos.le ?_ ?_
    · intro p hpK
      refine ⟨(p.1, alphaFractal hv f b hb α hα p.1), ?_, ?_⟩
      · simp only [G, coe_alphaFractalGraphCompacts, mem_alphaFractalGraph_iff]
      · have hp_le : |p.2 - alphaFractal hv f b hb α hα p.1| ≤ M n :=
          le_csSup ((K n).isCompact.image hφ_cont).bddAbove ⟨p, hpK, rfl⟩
        rw [Prod.dist_eq, max_le_iff]
        refine ⟨by simp only [dist_self, hε2_pos.le], ?_⟩
        rw [Real.dist_eq]
        exact hp_le.trans (hMn.le.trans (by linarith))
    · intro g hgG
      have hg_eq : g.2 = alphaFractal hv f b hb α hα g.1 := by
        simpa only [G, coe_alphaFractalGraphCompacts, mem_alphaFractalGraph_iff] using hgG
      have hhaus_base : hausdorffDist (projGasketCompacts (K n) : Set Plane) (gasketSet v) < η :=
        hdist_base
      have hfin : hausdorffEDist (projGasketCompacts (K n) : Set Plane) (gasketSet v) ≠ ⊤ :=
        edist_ne_top (projGasketCompacts (K n)) (gasketCompacts v)
      have hmem_gasket : g.1.1 ∈ gasketSet v := g.1.2
      obtain ⟨x, hxπ, hx_dist⟩ := exists_dist_lt_of_hausdorffDist_lt' hmem_gasket hhaus_base hfin
      simp only [projGasketCompacts, NonemptyCompacts.coe_map, mem_image] at hxπ
      rcases hxπ with ⟨t, ⟨⟨t', y⟩, htyK, hft⟩, htx⟩
      dsimp at hft
      subst hft
      refine ⟨(t', y), htyK, ?_⟩
      have hdist_sub : dist g.1 t' < η := by
        have hgt : dist t'.1 g.1.1 < η := htx.symm ▸ hx_dist
        simpa only [Subtype.dist_eq, dist_comm] using hgt
      have hdist_ts : dist g.1 t' < δ := hdist_sub.trans_le (min_le_right _ _)
      have hdist_ts_half : dist g.1 t' < ε / 2 := hdist_sub.trans_le (min_le_left _ _)
      have hf_diff : dist (alphaFractal hv f b hb α hα g.1) (alphaFractal hv f b hb α hα t') <
          ε / 4 := hδ hdist_ts
      have hy_le : |y - alphaFractal hv f b hb α hα t'| ≤ M n :=
        le_csSup ((K n).isCompact.image hφ_cont).bddAbove ⟨(t', y), htyK, rfl⟩
      rw [Prod.dist_eq, max_le_iff]
      refine ⟨hdist_ts_half.le, ?_⟩
      calc dist g.2 y
          ≤ dist g.2 (alphaFractal hv f b hb α hα t') +
              dist (alphaFractal hv f b hb α hα t') y := dist_triangle _ _ _
        _ ≤ ε / 4 + ε / 4 := by
            refine add_le_add (hg_eq ▸ hf_diff.le) ?_
            rw [dist_comm, Real.dist_eq]
            exact hy_le.trans hMn.le
        _ = ε / 2 := by ring
  exact hle.trans_lt (half_lt_self hε)

/-- Uniqueness of the $\alpha$-fractal function $f_b^\alpha$: any continuous function on
$\triangle$ satisfying functional equation (1) equals `alphaFractal hv f b hb α hα`. -/
theorem alphaFractal_unique_of_functional_eq {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1)
    {g : C(Gasket v, ℝ)}
    (hg : ∀ (i : Fin 3) (t : Gasket v) (ht : t.1 ∈ gasketMap v i '' gasketSet v),
      g t = f t + α i *
        (g ⟨gasketInvMap v i t.1, gasketInvMap_mem_gasketSet ht⟩ -
          b ⟨gasketInvMap v i t.1, gasketInvMap_mem_gasketSet ht⟩)) :
    g = alphaFractal hv f b hb α hα := by
  set h := alphaFractal hv f b hb α hα
  have hpt : ∀ t : Gasket v, ‖(g - h) t‖ ≤ ‖α‖ * ‖g - h‖ := by
    intro t
    have ht_u : t.1 ∈ ⋃ i : Fin 3, gasketMap v i '' gasketSet v :=
      (iUnion_gasketMap_gasketSet v).symm ▸ t.2
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht_u
    let s : Gasket v := ⟨gasketInvMap v i t.1, gasketInvMap_mem_gasketSet hi⟩
    have hgt := hg i t hi
    have hht := alphaFractal_functional_eq hv f b hb α hα i hi
    change |g t - h t| ≤ ‖α‖ * ‖g - h‖
    have hdiff : g t - h t = α i * (g s - h s) := by
      rw [hgt, hht]
      change (f t + α i * (g s - b s)) - (f t + α i * (h s - b s)) = α i * (g s - h s)
      ring
    rw [hdiff, abs_mul]
    exact mul_le_mul (norm_le_pi_norm α i) ((g - h).norm_coe_le_norm s)
      (abs_nonneg _) (norm_nonneg _)
  have hnorm : ‖g - h‖ ≤ ‖α‖ * ‖g - h‖ :=
    (ContinuousMap.norm_le (g - h) (mul_nonneg (norm_nonneg α) (norm_nonneg _))).mpr hpt
  have hzero : ‖g - h‖ = 0 := by nlinarith [norm_nonneg (g - h)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Theorem 2.1 of Agrawal–Prajapati–Sahu–Som (`arXiv:2304.11866`, citing Agrawal–Som 2021):
for $f \in C(\triangle, \mathbb{R})$, $b \in X_f$, and $\|\alpha\|_\infty < 1$, the IFS
$\mathcal{J}$ has unique attractor $graph(f_b^\alpha)$ (both as the unique nonempty compact
invariant set and as the Hausdorff limit of all Hutchinson iterates), the continuous function
$f_b^\alpha$ satisfies $f_b^\alpha|_{V_1} = f|_{V_1}$, and it obeys functional equation (1) on
every cell $u_i(\triangle)$. -/
theorem theorem_2_1 {v : Fin 3 → Plane} (hv : IsEquilateralTriple v)
    (f b : C(Gasket v, ℝ)) (hb : b ∈ interpSubspace v f) (α : Fin 3 → ℝ) (hα : ‖α‖ < 1) :
    (∀ K : NonemptyCompacts (Gasket v × ℝ),
      Dynamics.hutchinsonOp (gasketIFSMap v f b α) (continuous_gasketIFSMap v f b α) K = K ↔
        K = alphaFractalGraphCompacts hv f b hb α hα) ∧
    (∀ K₀ : NonemptyCompacts (Gasket v × ℝ),
      Tendsto
        (fun n ↦ (Dynamics.hutchinsonOp (gasketIFSMap v f b α)
          (continuous_gasketIFSMap v f b α))^[n] K₀)
        atTop (𝓝 (alphaFractalGraphCompacts hv f b hb α hα))) ∧
    (∀ p : Gasket v, p.1 ∈ vertexSet1 v → alphaFractal hv f b hb α hα p = f p) ∧
    (∀ (i : Fin 3) (t : Gasket v) (ht : t.1 ∈ gasketMap v i '' gasketSet v),
      alphaFractal hv f b hb α hα t =
        f t + α i *
          (alphaFractal hv f b hb α hα ⟨gasketInvMap v i t.1, gasketInvMap_mem_gasketSet ht⟩ -
            b ⟨gasketInvMap v i t.1, gasketInvMap_mem_gasketSet ht⟩)) := by
  refine ⟨fun K ↦ ⟨fun hK ↦ ?_, fun hK ↦ ?_⟩, tendsto_iterate_gasketIFS hv f b hb α hα,
    fun p hp ↦ alphaFractal_eq_on_vertexSet1 hv f b hb α hα hp,
    fun i t ht ↦ alphaFractal_functional_eq hv f b hb α hα i ht⟩
  · obtain ⟨G, _, huniq⟩ := existsUnique_fixedPoint_gasketIFS hv f b hb α hα
    have hG_fix :
        Dynamics.hutchinsonOp (gasketIFSMap v f b α) (continuous_gasketIFSMap v f b α)
          (alphaFractalGraphCompacts hv f b hb α hα) =
        alphaFractalGraphCompacts hv f b hb α hα :=
      NonemptyCompacts.ext (iUnion_gasketIFSMap_alphaFractalGraph_eq hv f b hb α hα)
    exact (huniq K hK).trans (huniq _ hG_fix).symm
  · subst hK
    exact NonemptyCompacts.ext (iUnion_gasketIFSMap_alphaFractalGraph_eq hv f b hb α hα)

end AlphaFractalAndTheorem21

end Papers.arxiv_2304_11866
