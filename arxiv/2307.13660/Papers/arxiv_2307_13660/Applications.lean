module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Oles, "Computing the
   Gromov--Hausdorff distance using gradient methods", arXiv:2307.13660 (v4),
   https://arxiv.org/abs/2307.13660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.ScaleStabilizer
public import Papers.arxiv_2307_13660.PolytopeFaces
public import Papers.arxiv_2307_13660.Relaxation

/-!
# Figure 1 Counterexample, Diameter/Radius Stopping Criterion, Scaling, and Isometries

This module formalizes the geometric counterexample of Figure 1 and
the theoretical properties underlying the synthetic experiments and `dgh` solver in Sections 1, 4,
and 4.1 of Vladyslav Oles, *Computing the Gromov--Hausdorff distance using gradient methods*
(`arXiv:2307.13660v4`), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_13660.Fig1X`, `Papers.arxiv_2307_13660.Fig1Y`,
  `Papers.arxiv_2307_13660.fig1F`, `Papers.arxiv_2307_13660.fig1G`: the 4-point spaces and
  non-bijective optimal bidirectional mapping pair from Figure 1.
- `Papers.arxiv_2307_13660.matrixDistortion_fig1_eq`,
  `Papers.arxiv_2307_13660.ghDist_fig1_eq`,
  `Papers.arxiv_2307_13660.bijection_matrixDistortion_fig1_ge`,
  `Papers.arxiv_2307_13660.exists_bijection_matrixDistortion_fig1_eq`: exact distortion $a$,
  Gromov--Hausdorff distance $a/2$, and bijective distortion minimum $b - a$ on Figure 1.
- `Papers.arxiv_2307_13660.metricRadius`,
  `Papers.arxiv_2307_13660.ghDist_ge_half_max_abs_diam_rad`,
  `Papers.arxiv_2307_13660.ghDist_eq_of_matrixDistortion_eq_diam_rad_lb`: Mémoli's diameter/radius
  lower bound and exactness stopping criterion from Section 4.
- `Papers.arxiv_2307_13660.matrixDistortion_scale_eq`,
  `Papers.arxiv_2307_13660.relaxObj_scale_eq`: distance-scaling equivariance on canonical
  `Metric.Scaled s X` (`\sigma_c(s\mathbf{X}, s\mathbf{Y}) = \sigma_{c^s}(\mathbf{X}, \mathbf{Y})`).
- `Papers.arxiv_2307_13660.argmin_relaxObj_eq_isometries_of_isometric`,
  `Papers.arxiv_2307_13660.argmin_relaxObj_eq_argmin_matrixDistortion_of_isometric`,
  `Papers.arxiv_2307_13660.vertexProj_mem_argmin_of_isometric`: characterization of minimizers
  between isometric spaces for all $c > 1$ (Section 4.1).

## Source correspondence

In `sections/1_introduction.tex`, `tikz/nonbijective.tikz`, and
`sections/4_numerical.tex`:
- Section 1 (Figure 1, `tikz/nonbijective.tikz`): `Fig1X`, `Fig1Y`, `fig1F`,
  `fig1G`, `matrixDistortion_fig1_eq`, `ghDist_fig1_eq`, `bijection_matrixDistortion_fig1_ge`,
  `exists_bijection_matrixDistortion_fig1_eq`.
- Section 4: `metricRadius`, `ghDist_ge_half_max_abs_diam_rad`,
  `ghDist_eq_of_matrixDistortion_eq_diam_rad_lb`, `scaledSumEquiv`, `scaledSumEquivSwap`,
  `matrixDistortion_scale_eq`, `relaxObj_scale_eq`.
- Section 4.1: `argmin_relaxObj_eq_isometries_of_isometric`,
  `argmin_relaxObj_eq_argmin_matrixDistortion_of_isometric`,
  `vertexProj_mem_argmin_of_isometric`.
-/

public section

open Filter Metric Set
open scoped Matrix ENNReal NNReal

namespace Papers.arxiv_2307_13660

/-! ### Figure 1: Non-Bijective Optimal Bidirectional Mapping Pair -/

section FigureOne

/-- Positive short-distance parameter used to define the unconditional metric on Figure 1. -/
@[nolint defsWithUnderscore]
noncomputable def fig1Short (a : ℝ) : ℝ :=
  if 0 < a then a else 1

/-- Long-distance parameter exceeding `fig1Short a` used to define the unconditional metric on
Figure 1. -/
@[nolint defsWithUnderscore]
noncomputable def fig1Long (a b : ℝ) : ℝ :=
  if 0 < a ∧ a ≤ b then b else fig1Short a + 1

private theorem fig1Short_pos (a : ℝ) : 0 < fig1Short a := by
  dsimp [fig1Short]; split_ifs with h <;> linarith

private theorem fig1Short_le_fig1Long (a b : ℝ) : fig1Short a ≤ fig1Long a b := by
  dsimp [fig1Long]; split_ifs with h
  · dsimp [fig1Short]; simp [h.1, h.2]
  · linarith [fig1Short_pos a]

/-- Pairwise distance function on `Fin 4` for the space $X$ in Figure 1. -/
@[nolint defsWithUnderscore]
def fig1RawDistX (s l : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then s
  else l

/-- Pairwise distance function on `Fin 4` for the space $Y$ in Figure 1. -/
@[nolint defsWithUnderscore]
def fig1RawDistY (s l : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if i = 0 ∨ j = 0 then l
  else s

private theorem fig1RawDistX_self (s l : ℝ) (i : Fin 4) : fig1RawDistX s l i i = 0 := by
  simp [fig1RawDistX]

private theorem fig1RawDistX_comm (s l : ℝ) (i j : Fin 4) :
    fig1RawDistX s l i j = fig1RawDistX s l j i := by
  fin_cases i <;> fin_cases j <;> simp [fig1RawDistX]

private theorem fig1RawDistX_eq_zero_iff {s l : ℝ} (hs : 0 < s) (hsl : s ≤ l) (i j : Fin 4) :
    fig1RawDistX s l i j = 0 ↔ i = j := by
  fin_cases i <;> fin_cases j <;> simp [fig1RawDistX, hs.ne', (show 0 < l by linarith).ne']

private theorem fig1RawDistX_triangle {s l : ℝ} (hs : 0 < s) (hsl : s ≤ l) (i j k : Fin 4) :
    fig1RawDistX s l i k ≤ fig1RawDistX s l i j + fig1RawDistX s l j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [fig1RawDistX] <;> linarith

private theorem fig1RawDistY_self (s l : ℝ) (i : Fin 4) : fig1RawDistY s l i i = 0 := by
  simp [fig1RawDistY]

private theorem fig1RawDistY_comm (s l : ℝ) (i j : Fin 4) :
    fig1RawDistY s l i j = fig1RawDistY s l j i := by
  fin_cases i <;> fin_cases j <;> simp [fig1RawDistY]

private theorem fig1RawDistY_eq_zero_iff {s l : ℝ} (hs : 0 < s) (hsl : s ≤ l) (i j : Fin 4) :
    fig1RawDistY s l i j = 0 ↔ i = j := by
  fin_cases i <;> fin_cases j <;> simp [fig1RawDistY, hs.ne', (show 0 < l by linarith).ne']

private theorem fig1RawDistY_triangle {s l : ℝ} (hs : 0 < s) (hsl : s ≤ l) (i j k : Fin 4) :
    fig1RawDistY s l i k ≤ fig1RawDistY s l i j + fig1RawDistY s l j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [fig1RawDistY] <;> linarith

/-- The 4-point space $X$ from Figure 1: two pairs $\{0, 1\}$ and
$\{2, 3\}$ at short distance $a$ separated by long distance $b$. -/
@[ext]
structure Fig1X (a b : ℝ) where
  /-- Underlying point index in `Fin 4`. -/
  val : Fin 4

attribute [nolint defsWithUnderscore] Fig1X.val

/-- The 4-point space $Y$ from Figure 1: an isolated apex $0$ at
long distance $b$ from a 3-point cluster $\{1, 2, 3\}$ of pairwise short distance $a$. -/
@[ext]
structure Fig1Y (a b : ℝ) where
  /-- Underlying point index in `Fin 4`. -/
  val : Fin 4

attribute [nolint defsWithUnderscore] Fig1Y.val

/-- Decidable equality on `Fig1X a b` inherited from `Fin 4`. -/
@[nolint defsWithUnderscore]
scoped instance (a b : ℝ) : DecidableEq (Fig1X a b) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) Fig1X.ext_iff.symm

/-- Decidable equality on `Fig1Y a b` inherited from `Fin 4`. -/
@[nolint defsWithUnderscore]
scoped instance (a b : ℝ) : DecidableEq (Fig1Y a b) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) Fig1Y.ext_iff.symm

/-- Nonemptiness of `Fig1X a b`. -/
scoped instance (a b : ℝ) : Nonempty (Fig1X a b) := ⟨⟨0⟩⟩

/-- Nonemptiness of `Fig1Y a b`. -/
scoped instance (a b : ℝ) : Nonempty (Fig1Y a b) := ⟨⟨0⟩⟩

/-- Finiteness of `Fig1X a b` via equivalence with `Fin 4`. -/
@[nolint defsWithUnderscore]
scoped instance (a b : ℝ) : Fintype (Fig1X a b) :=
  Fintype.ofEquiv (Fin 4) ⟨fun i ↦ ⟨i⟩, fun x ↦ x.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finiteness of `Fig1Y a b` via equivalence with `Fin 4`. -/
@[nolint defsWithUnderscore]
scoped instance (a b : ℝ) : Fintype (Fig1Y a b) :=
  Fintype.ofEquiv (Fin 4) ⟨fun i ↦ ⟨i⟩, fun y ↦ y.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Metric space structure on `Fig1X a b` for Figure 1. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instMetricSpaceFig1X (a b : ℝ) : MetricSpace (Fig1X a b) where
  dist x y := fig1RawDistX (fig1Short a) (fig1Long a b) x.val y.val
  dist_self x := by exact fig1RawDistX_self _ _ x.val
  dist_comm x y := by exact fig1RawDistX_comm _ _ x.val y.val
  dist_triangle x y z := by
    exact fig1RawDistX_triangle (fig1Short_pos a) (fig1Short_le_fig1Long a b) x.val y.val z.val
  eq_of_dist_eq_zero h := by
    exact Fig1X.ext
      ((fig1RawDistX_eq_zero_iff (fig1Short_pos a) (fig1Short_le_fig1Long a b) _ _).mp h)

/-- Metric space structure on `Fig1Y a b` for Figure 1. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instMetricSpaceFig1Y (a b : ℝ) : MetricSpace (Fig1Y a b) where
  dist x y := fig1RawDistY (fig1Short a) (fig1Long a b) x.val y.val
  dist_self x := by exact fig1RawDistY_self _ _ x.val
  dist_comm x y := by exact fig1RawDistY_comm _ _ x.val y.val
  dist_triangle x y z := by
    exact fig1RawDistY_triangle (fig1Short_pos a) (fig1Short_le_fig1Long a b) x.val y.val z.val
  eq_of_dist_eq_zero h := by
    exact Fig1Y.ext
      ((fig1RawDistY_eq_zero_iff (fig1Short_pos a) (fig1Short_le_fig1Long a b) _ _).mp h)

private theorem dist_fig1X_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x y : Fig1X a b) :
    dist x y = fig1RawDistX a b x.val y.val := by
  have hdef : dist x y = fig1RawDistX (fig1Short a) (fig1Long a b) x.val y.val := rfl
  have hs : fig1Short a = a := ite_eq_left_iff.mpr fun h ↦ (h ha).elim
  have hl : fig1Long a b = b := ite_eq_left_iff.mpr fun h ↦ (h ⟨ha, hab⟩).elim
  rw [hdef, hs, hl]

private theorem dist_fig1Y_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x y : Fig1Y a b) :
    dist x y = fig1RawDistY a b x.val y.val := by
  have hdef : dist x y = fig1RawDistY (fig1Short a) (fig1Long a b) x.val y.val := rfl
  have hs : fig1Short a = a := ite_eq_left_iff.mpr fun h ↦ (h ha).elim
  have hl : fig1Long a b = b := ite_eq_left_iff.mpr fun h ↦ (h ⟨ha, hab⟩).elim
  rw [hdef, hs, hl]

/-- Forward map $f : X \to Y$ in Figure 1 (`tikz/nonbijective.tikz`): $0 \mapsto 0, 1 \mapsto 0,
2 \mapsto 2, 3 \mapsto 1$. -/
@[nolint defsWithUnderscore, expose]
def fig1F (a b : ℝ) (x : Fig1X a b) : Fig1Y a b :=
  ⟨![0, 0, 2, 1] x.val⟩

/-- Definitional formula for `fig1F`. -/
theorem fig1F_def (a b : ℝ) (x : Fig1X a b) :
    fig1F a b x = ⟨![0, 0, 2, 1] x.val⟩ :=
  rfl

/-- Backward map $g : Y \to X$ in Figure 1 (`tikz/nonbijective.tikz`): $0 \mapsto 0, 1 \mapsto 3,
2 \mapsto 2, 3 \mapsto 2$. -/
@[nolint defsWithUnderscore, expose]
def fig1G (a b : ℝ) (y : Fig1Y a b) : Fig1X a b :=
  ⟨![0, 3, 2, 2] y.val⟩

/-- Definitional formula for `fig1G`. -/
theorem fig1G_def (a b : ℝ) (y : Fig1Y a b) :
    fig1G a b y = ⟨![0, 3, 2, 2] y.val⟩ :=
  rfl

/-- The non-bijective mapping pair `(fig1F a b, fig1G a b)` of Figure 1 achieves matrix distortion
equal to the short distance $a$ whenever $0 < a \le b$. -/
theorem matrixDistortion_fig1_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    matrixDistortion (Fig1X a b) (Fig1Y a b)
      (mappingPairToMatrix (fig1F a b, fig1G a b)) = a := by
  have hblk := diffMatrix_mappingPairToMatrix (fig1F a b) (fig1G a b)
  refine le_antisymm ?_ ?_
  · rw [matrixDistortion_def, entrywiseSupNorm_le_iff]
    rintro (⟨x⟩ | ⟨x⟩) (⟨x'⟩ | ⟨x'⟩)
    · rw [hblk.1, dist_fig1X_eq ha hab, dist_fig1Y_eq ha hab]
      fin_cases x <;> fin_cases x' <;>
        simp [fig1F_def, fig1RawDistX, fig1RawDistY, abs_of_pos ha, ha.le]
    · rw [hblk.2.1, dist_fig1Y_eq ha hab, dist_fig1X_eq ha hab]
      fin_cases x <;> fin_cases x' <;>
        simp [fig1F_def, fig1G_def, fig1RawDistX, fig1RawDistY, abs_of_pos ha, ha.le]
    · rw [hblk.2.2.1, dist_fig1X_eq ha hab, dist_fig1Y_eq ha hab]
      fin_cases x <;> fin_cases x' <;>
        simp [fig1F_def, fig1G_def, fig1RawDistX, fig1RawDistY, abs_of_pos ha, ha.le]
    · rw [hblk.2.2.2, dist_fig1Y_eq ha hab, dist_fig1X_eq ha hab]
      fin_cases x <;> fin_cases x' <;>
        simp [fig1G_def, fig1RawDistX, fig1RawDistY, abs_of_pos ha, ha.le]
  · have hle := abs_apply_le_entrywiseSupNorm
      (diffMatrix (Fig1X a b) (Fig1Y a b) (mappingPairToMatrix (fig1F a b, fig1G a b)))
      (Sum.inl ⟨0⟩) (Sum.inl ⟨1⟩)
    rw [← matrixDistortion_def, hblk.1, dist_fig1X_eq ha hab, dist_fig1Y_eq ha hab] at hle
    simpa [fig1F_def, fig1RawDistX, fig1RawDistY, abs_of_pos ha] using hle

private lemma fig1RawDistX_eq_a_of_abs_a_sub_lt {a b : ℝ} (ha : 0 < a) (hab : 2 * a < b)
    (u v : Fin 4) (hlt : |a - fig1RawDistX a b u v| < a) :
    fig1RawDistX a b u v = a := by
  fin_cases u <;> fin_cases v <;>
    simp [fig1RawDistX, abs_of_pos ha, abs_of_neg (show a - b < 0 by linarith)] at hlt ⊢ <;>
    linarith

private lemma not_fig1RawDistX_all_eq_a {a b : ℝ} (ha : 0 < a) (hab : a < b) (u v w : Fin 4) :
    ¬ (fig1RawDistX a b u v = a ∧ fig1RawDistX a b u w = a ∧ fig1RawDistX a b v w = a) := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;> simp [fig1RawDistX, ha.ne] <;> linarith

/-- In Figure 1 with $0 < a$ and $2a < b$, the Gromov--Hausdorff distance between $X$ and $Y$
equals $a / 2$. -/
theorem ghDist_fig1_eq {a b : ℝ} (ha : 0 < a) (hab : 2 * a < b) :
    GromovHausdorff.ghDist (Fig1X a b) (Fig1Y a b) = a / 2 := by
  have hab' : a ≤ b := by linarith
  refine le_antisymm ?_ ?_
  · rw [ghDist_eq_half_sInf_matrixDistortion]
    have hbdd : BddBelow (matrixDistortion (Fig1X a b) (Fig1Y a b) ''
        biMappingVertices (Fig1X a b) (Fig1Y a b)) :=
      ⟨0, by rintro _ ⟨R, _, rfl⟩; exact entrywiseSupNorm_nonneg _⟩
    have hcs : sInf (matrixDistortion (Fig1X a b) (Fig1Y a b) ''
        biMappingVertices (Fig1X a b) (Fig1Y a b)) ≤
        matrixDistortion (Fig1X a b) (Fig1Y a b) (mappingPairToMatrix (fig1F a b, fig1G a b)) :=
      csInf_le hbdd ⟨_, mappingPairToMatrix_mem_biMappingVertices _, rfl⟩
    rw [matrixDistortion_fig1_eq ha hab'] at hcs
    linarith
  · rw [ghDist_eq_half_sInf_matrixDistortion]
    have hne : (matrixDistortion (Fig1X a b) (Fig1Y a b) ''
        biMappingVertices (Fig1X a b) (Fig1Y a b)).Nonempty :=
      (nonempty_biMappingVertices _ _).image _
    suffices hcs : a ≤ sInf (matrixDistortion (Fig1X a b) (Fig1Y a b) ''
        biMappingVertices (Fig1X a b) (Fig1Y a b)) by linarith
    refine le_csInf hne ?_
    rintro _ ⟨R, hR, rfl⟩
    by_contra hlt_a
    push Not at hlt_a
    let fg := (mappingPairEquivBiMappingVertices (Fig1X a b) (Fig1Y a b)).symm ⟨R, hR⟩
    have hfg : mappingPairToMatrix fg = R := by
      rw [← mappingPairEquivBiMappingVertices_apply]
      exact congrArg Subtype.val
        ((mappingPairEquivBiMappingVertices (Fig1X a b) (Fig1Y a b)).apply_symm_apply ⟨R, hR⟩)
    rw [← hfg] at hlt_a
    have hblk := diffMatrix_mappingPairToMatrix fg.1 fg.2
    have hpair : ∀ y₁ y₂ : Fin 4, fig1RawDistY a b y₁ y₂ = a →
        fig1RawDistX a b (fg.2 ⟨y₁⟩).val (fg.2 ⟨y₂⟩).val = a := by
      intro y₁ y₂ hdy
      have hle := abs_apply_le_entrywiseSupNorm
        (diffMatrix (Fig1X a b) (Fig1Y a b) (mappingPairToMatrix fg))
        (Sum.inr ⟨y₁⟩) (Sum.inr ⟨y₂⟩)
      rw [← matrixDistortion_def, hblk.2.2.2, dist_fig1Y_eq ha hab', dist_fig1X_eq ha hab',
        hdy] at hle
      exact fig1RawDistX_eq_a_of_abs_a_sub_lt ha hab _ _ (hle.trans_lt hlt_a)
    exact not_fig1RawDistX_all_eq_a ha (by linarith)
      (fg.2 ⟨1⟩).val (fg.2 ⟨2⟩).val (fg.2 ⟨3⟩).val
      ⟨hpair 1 2 (by simp [fig1RawDistY]),
       hpair 1 3 (by simp [fig1RawDistY]),
       hpair 2 3 (by simp [fig1RawDistY])⟩

/-- In Figure 1 with $0 < a$ and $2a < b$, every bijection $e : X \simeq Y$ incurs distortion at
least $b - a > a$, so no bijective mapping pair can minimize distortion. -/
theorem bijection_matrixDistortion_fig1_ge {a b : ℝ} (ha : 0 < a) (hab : 2 * a < b)
    (e : Fig1X a b ≃ Fig1Y a b) :
    b - a ≤ matrixDistortion (Fig1X a b) (Fig1Y a b)
      (mappingPairToMatrix (e, e.symm)) := by
  have hab' : a ≤ b := by linarith
  have hblk := diffMatrix_mappingPairToMatrix e e.symm
  let x₀ : Fig1X a b := e.symm ⟨0⟩
  have hx₀ : e x₀ = ⟨0⟩ := e.apply_symm_apply ⟨0⟩
  let x₁ : Fig1X a b := ⟨![1, 0, 3, 2] x₀.val⟩
  have hne : x₁ ≠ x₀ := by
    intro heq
    have hv : (![1, 0, 3, 2] : Fin 4 → Fin 4) x₀.val = x₀.val := congrArg Fig1X.val heq
    generalize x₀.val = u at hv
    revert hv
    fin_cases u <;> simp
  have he_ne : e x₁ ≠ ⟨0⟩ := by
    rw [← hx₀]
    exact fun h ↦ hne (e.injective h)
  have hle := abs_apply_le_entrywiseSupNorm
    (diffMatrix (Fig1X a b) (Fig1Y a b) (mappingPairToMatrix (e, e.symm)))
    (Sum.inl x₀) (Sum.inl x₁)
  rw [← matrixDistortion_def, hblk.1, hx₀, dist_fig1X_eq ha hab', dist_fig1Y_eq ha hab'] at hle
  have hdx : fig1RawDistX a b x₀.val x₁.val = a := by
    dsimp [x₁]
    generalize x₀.val = u
    fin_cases u <;> simp [fig1RawDistX]
  have hdy : fig1RawDistY a b 0 (e x₁).val = b := by
    have hv : (e x₁).val ≠ 0 := fun h ↦ he_ne (Fig1Y.ext h)
    generalize (e x₁).val = w at hv
    revert hv
    fin_cases w <;> simp [fig1RawDistY]
  rw [hdx, hdy, abs_sub_comm, abs_of_pos (show 0 < b - a by linarith)] at hle
  exact hle

/-- The identity-index bijection $e_0 : X \simeq Y$ in Figure 1 achieves distortion $b - a$
whenever $0 < a \le b$, showing that the minimum distortion over bijections equals $b - a$. -/
theorem exists_bijection_matrixDistortion_fig1_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ e : Fig1X a b ≃ Fig1Y a b,
      matrixDistortion (Fig1X a b) (Fig1Y a b)
        (mappingPairToMatrix (e, e.symm)) = b - a := by
  let e₀ : Fig1X a b ≃ Fig1Y a b :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hab_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hba_np : a - b ≤ 0 := sub_nonpos.mpr hab
  refine ⟨e₀, le_antisymm ?_ ?_⟩
  · have hblk := diffMatrix_mappingPairToMatrix e₀ e₀.symm
    rw [matrixDistortion_def, entrywiseSupNorm_le_iff]
    rintro (⟨i⟩ | ⟨i⟩) (⟨j⟩ | ⟨j⟩)
    · rw [hblk.1, dist_fig1X_eq ha hab, dist_fig1Y_eq ha hab]
      fin_cases i <;> fin_cases j <;>
        simp [e₀, fig1RawDistX, fig1RawDistY, abs_of_nonneg hab_nn, abs_of_nonpos hba_np, hab_nn]
    · rw [hblk.2.1, dist_fig1Y_eq ha hab, dist_fig1X_eq ha hab]
      fin_cases i <;> fin_cases j <;>
        simp [e₀, fig1RawDistX, fig1RawDistY, abs_of_nonneg hab_nn, abs_of_nonpos hba_np, hab_nn]
    · rw [hblk.2.2.1, dist_fig1X_eq ha hab, dist_fig1Y_eq ha hab]
      fin_cases i <;> fin_cases j <;>
        simp [e₀, fig1RawDistX, fig1RawDistY, abs_of_nonneg hab_nn, abs_of_nonpos hba_np, hab_nn]
    · rw [hblk.2.2.2, dist_fig1Y_eq ha hab, dist_fig1X_eq ha hab]
      fin_cases i <;> fin_cases j <;>
        simp [e₀, fig1RawDistX, fig1RawDistY, abs_of_nonneg hab_nn, abs_of_nonpos hba_np, hab_nn]
  · have hblk := diffMatrix_mappingPairToMatrix e₀ e₀.symm
    have hle := abs_apply_le_entrywiseSupNorm
      (diffMatrix (Fig1X a b) (Fig1Y a b) (mappingPairToMatrix (e₀, e₀.symm)))
      (Sum.inl ⟨0⟩) (Sum.inl ⟨1⟩)
    rw [← matrixDistortion_def, hblk.1, dist_fig1X_eq ha hab, dist_fig1Y_eq ha hab] at hle
    simpa [e₀, fig1RawDistX, fig1RawDistY, abs_of_nonpos hba_np] using hle

end FigureOne

/-! ### Section 4: Diameter/Radius Lower Bound, Scaling, and Isometric Copies -/

section NumericalProperties

/-- Metric radius $\mathrm{rad}(X) = \min_{x \in X} \max_{x' \in X} d_X(x, x')$ of a finite
nonempty pseudometric space. -/
@[nolint defsWithUnderscore, expose]
def metricRadius (X : Type*) [Fintype X] [Nonempty X] [PseudoMetricSpace X] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun x : X ↦
    Finset.univ.sup' Finset.univ_nonempty fun x' : X ↦ dist x x'

/-- Definitional formula for `metricRadius`. -/
theorem metricRadius_def (X : Type*) [Fintype X] [Nonempty X] [PseudoMetricSpace X] :
    metricRadius X =
      Finset.univ.inf' Finset.univ_nonempty fun x : X ↦
        Finset.univ.sup' Finset.univ_nonempty fun x' : X ↦ dist x x' :=
  rfl

private theorem diam_univ_eq_sup'_prod (X : Type*) [Fintype X] [Nonempty X] [MetricSpace X] :
    Metric.diam (Set.univ : Set X) =
      Finset.univ.sup' Finset.univ_nonempty fun p : X × X ↦ dist p.1 p.2 := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : X × X ↦ dist p.1 p.2
  have hM_nn : 0 ≤ M := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact (dist_nonneg (x := x₀) (y := x₀)).trans
      (Finset.le_sup' (fun p : X × X ↦ dist p.1 p.2) (Finset.mem_univ (x₀, x₀)))
  refine le_antisymm ?_ ?_
  · exact Metric.diam_le_of_forall_dist_le hM_nn fun x _ x' _ ↦
      Finset.le_sup' (fun p : X × X ↦ dist p.1 p.2) (Finset.mem_univ (x, x'))
  · rw [Finset.sup'_le_iff]
    rintro ⟨x, x'⟩ _
    exact Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded (Set.mem_univ x) (Set.mem_univ x')

private theorem diam_le_diam_add_distortion {A B : Type*} [Finite A] [Finite B]
    [Nonempty A] [MetricSpace A] [MetricSpace B] {S : Set (A × B)}
    (hS : Metric.IsCorrespondence S) (hSfin : Metric.edistortion S ≠ ⊤) :
    Metric.diam (Set.univ : Set A) ≤ Metric.diam (Set.univ : Set B) + Metric.distortion S := by
  let _ := Fintype.ofFinite A
  rw [diam_univ_eq_sup'_prod A, Finset.sup'_le_iff]
  rintro ⟨a₁, a₂⟩ _
  obtain ⟨b₁, hb₁⟩ := hS.exists_right a₁
  obtain ⟨b₂, hb₂⟩ := hS.exists_right a₂
  have hd := (abs_sub_le_iff.mp (Metric.abs_dist_sub_le_distortion hSfin hb₁ hb₂)).1
  have hb_le : dist b₁ b₂ ≤ Metric.diam (Set.univ : Set B) :=
    Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded (Set.mem_univ b₁) (Set.mem_univ b₂)
  linarith

private theorem metricRadius_le_metricRadius_add_distortion {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] [MetricSpace A] [MetricSpace B] {S : Set (A × B)}
    (hS : Metric.IsCorrespondence S) (hSfin : Metric.edistortion S ≠ ⊤) :
    metricRadius A ≤ metricRadius B + Metric.distortion S := by
  obtain ⟨b₀, -, hb₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun b : B ↦ Finset.univ.sup' Finset.univ_nonempty fun b' : B ↦ dist b b')
  obtain ⟨a₀, ha₀⟩ := hS.exists_left b₀
  have hinf_le : metricRadius A ≤
      Finset.univ.sup' Finset.univ_nonempty fun a' : A ↦ dist a₀ a' := by
    rw [metricRadius_def]
    exact Finset.inf'_le (fun a : A ↦ Finset.univ.sup' Finset.univ_nonempty fun a' : A ↦ dist a a')
      (Finset.mem_univ a₀)
  have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun a' : A ↦ dist a₀ a') ≤
      metricRadius B + Metric.distortion S := by
    rw [Finset.sup'_le_iff]
    intro a' _
    obtain ⟨b', hb'⟩ := hS.exists_right a'
    have hd := (abs_sub_le_iff.mp (Metric.abs_dist_sub_le_distortion hSfin ha₀ hb')).1
    have hb'_le : dist b₀ b' ≤ metricRadius B := by
      rw [metricRadius_def, hb₀]
      exact Finset.le_sup' (fun b : B ↦ dist b₀ b) (Finset.mem_univ b')
    linarith
  linarith

/-- Mémoli's diameter/radius lower bound (Section 4):
$\frac{1}{2} \max\{|\mathrm{diam}(X) - \mathrm{diam}(Y)|, |\mathrm{rad}(X) - \mathrm{rad}(Y)|\} \le
d_{\mathrm{GH}}(X, Y)$. -/
theorem ghDist_ge_half_max_abs_diam_rad (X Y : Type*) [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [MetricSpace X] [MetricSpace Y] :
    (1 / 2) * max |Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)|
      |metricRadius X - metricRadius Y| ≤ GromovHausdorff.ghDist X Y := by
  let R := GromovHausdorff.optimalCorrespondence X Y
  have hR : Metric.IsCorrespondence R := GromovHausdorff.isCorrespondence_optimalCorrespondence X Y
  have hfin : Metric.edistortion R ≠ ⊤ := Metric.edistortion_ne_top_of_boundedSpace R
  have hdis : Metric.distortion R = 2 * GromovHausdorff.ghDist X Y :=
    GromovHausdorff.distortion_optimalCorrespondence X Y
  have hdiam : |Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)| ≤
      2 * GromovHausdorff.ghDist X Y := by
    rw [abs_sub_le_iff, ← hdis]
    refine ⟨sub_le_iff_le_add'.mpr (diam_le_diam_add_distortion hR hfin), ?_⟩
    rw [← Metric.distortion_inv R]
    exact sub_le_iff_le_add'.mpr
      (diam_le_diam_add_distortion hR.inv (by simpa [Metric.edistortion_inv] using hfin))
  have hrad : |metricRadius X - metricRadius Y| ≤ 2 * GromovHausdorff.ghDist X Y := by
    rw [abs_sub_le_iff, ← hdis]
    refine ⟨sub_le_iff_le_add'.mpr (metricRadius_le_metricRadius_add_distortion hR hfin), ?_⟩
    rw [← Metric.distortion_inv R]
    exact sub_le_iff_le_add'.mpr
      (metricRadius_le_metricRadius_add_distortion hR.inv
        (by simpa [Metric.edistortion_inv] using hfin))
  have hmax : max |Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)|
      |metricRadius X - metricRadius Y| ≤ 2 * GromovHausdorff.ghDist X Y :=
    max_le hdiam hrad
  linarith

/-- Exactness stopping criterion in `dgh` (Section 4): whenever a candidate vertex
$\mathbf{R} \in \mathcal{R}$ achieves $\frac{1}{2}\mathrm{dis}(\mathbf{R}) = \frac{1}{2}
\max\{|\mathrm{diam}(X) - \mathrm{diam}(Y)|, |\mathrm{rad}(X) - \mathrm{rad}(Y)|\}$, the
Gromov--Hausdorff distance is found exactly: $d_{\mathrm{GH}}(X, Y) =
\frac{1}{2}\mathrm{dis}(\mathbf{R})$. -/
theorem ghDist_eq_of_matrixDistortion_eq_diam_rad_lb {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [MetricSpace X] [MetricSpace Y]
    {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hR : R ∈ biMappingVertices X Y)
    (heq : (1 / 2) * matrixDistortion X Y R =
      (1 / 2) * max |Metric.diam (Set.univ : Set X) - Metric.diam (Set.univ : Set Y)|
        |metricRadius X - metricRadius Y|) :
    GromovHausdorff.ghDist X Y = (1 / 2) * matrixDistortion X Y R := by
  refine le_antisymm ?_ ?_
  · rw [ghDist_eq_half_sInf_matrixDistortion]
    have hbdd : BddBelow (matrixDistortion X Y '' biMappingVertices X Y) :=
      ⟨0, by rintro _ ⟨M, _, rfl⟩; exact entrywiseSupNorm_nonneg _⟩
    have hcs := csInf_le hbdd ⟨R, hR, rfl⟩
    linarith
  · rw [heq]
    exact ghDist_ge_half_max_abs_diam_rad X Y

/-- Decidable equality on `Metric.Scaled s X` inherited from `X`. -/
@[nolint defsWithUnderscore]
scoped instance instDecidableEqScaled (s : ℝ≥0ˣ) (X : Type*) [DecidableEq X] :
    DecidableEq (Metric.Scaled s X) :=
  Equiv.decidableEq (Metric.Scaled.equiv s X).symm

/-- Nonemptiness of `Metric.Scaled s X` inherited from `X`. -/
scoped instance instNonemptyScaled (s : ℝ≥0ˣ) (X : Type*) [Nonempty X] :
    Nonempty (Metric.Scaled s X) :=
  ⟨Metric.Scaled.mk (Classical.arbitrary X)⟩

/-- Finiteness of `Metric.Scaled s X` inherited from `X`. -/
@[nolint defsWithUnderscore]
scoped instance instFintypeScaled (s : ℝ≥0ˣ) (X : Type*) [Fintype X] :
    Fintype (Metric.Scaled s X) :=
  Fintype.ofEquiv X (Metric.Scaled.equiv s X)

/-- Reindexing equivalence between `(Metric.Scaled s X ⊕ Metric.Scaled s Y)` and `X ⊕ Y`. -/
@[nolint defsWithUnderscore, expose]
def scaledSumEquiv (s : ℝ≥0ˣ) (X Y : Type*) :
    (Metric.Scaled s X ⊕ Metric.Scaled s Y) ≃ (X ⊕ Y) :=
  Equiv.sumCongr (Metric.Scaled.equiv s X).symm (Metric.Scaled.equiv s Y).symm

/-- Reindexing equivalence between `(Metric.Scaled s Y ⊕ Metric.Scaled s X)` and `Y ⊕ X`. -/
@[nolint defsWithUnderscore, expose]
def scaledSumEquivSwap (s : ℝ≥0ˣ) (X Y : Type*) :
    (Metric.Scaled s Y ⊕ Metric.Scaled s X) ≃ (Y ⊕ X) :=
  Equiv.sumCongr (Metric.Scaled.equiv s Y).symm (Metric.Scaled.equiv s X).symm

private lemma blockV_scaled_apply {s : ℝ≥0ˣ} {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (i j : X ⊕ Y) :
    blockV (Metric.Scaled s X) (Metric.Scaled s Y)
      ((scaledSumEquiv s X Y).symm i) ((scaledSumEquiv s X Y).symm j) =
    (s : ℝ) * blockV X Y i j := by
  rcases i with x | y <;> rcases j with x' | y' <;>
    simp [scaledSumEquiv, Metric.Scaled.dist_mk]

private lemma blockU_scaled_apply {s : ℝ≥0ˣ} {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (i j : Y ⊕ X) :
    blockU (Metric.Scaled s X) (Metric.Scaled s Y)
      ((scaledSumEquivSwap s X Y).symm i) ((scaledSumEquivSwap s X Y).symm j) =
    (s : ℝ) * blockU X Y i j := by
  rcases i with y | x <;> rcases j with y' | x' <;>
    simp [scaledSumEquivSwap, Metric.Scaled.dist_mk]

private lemma blockW_scaled_apply {s : ℝ≥0ˣ} {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (i : Y ⊕ X) (j : X ⊕ Y) :
    blockW (Metric.Scaled s X) (Metric.Scaled s Y)
      ((scaledSumEquivSwap s X Y).symm i) ((scaledSumEquiv s X Y).symm j) =
    (s : ℝ) * blockW X Y i j := by
  rcases i with y | x <;> rcases j with x' | y' <;>
    simp [scaledSumEquiv, scaledSumEquivSwap, Metric.Scaled.dist_mk]

private lemma mul_blockU_mul_transpose_scaled_apply {s : ℝ≥0ˣ} {X Y : Type*}
    [Fintype X] [Fintype Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) (i j : X ⊕ Y) :
    ((S.reindex (scaledSumEquiv s X Y).symm (scaledSumEquivSwap s X Y).symm) *
        blockU (Metric.Scaled s X) (Metric.Scaled s Y) *
        (S.reindex (scaledSumEquiv s X Y).symm (scaledSumEquivSwap s X Y).symm)ᵀ)
      ((scaledSumEquiv s X Y).symm i) ((scaledSumEquiv s X Y).symm j) =
    (s : ℝ) * (S * blockU X Y * Sᵀ) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, ← (scaledSumEquivSwap s X Y).symm.sum_comp,
    Equiv.symm_apply_apply, blockU_scaled_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma mul_blockW_scaled_apply {s : ℝ≥0ˣ} {X Y : Type*}
    [Fintype X] [Fintype Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) (i j : X ⊕ Y) :
    ((S.reindex (scaledSumEquiv s X Y).symm (scaledSumEquivSwap s X Y).symm) *
        blockW (Metric.Scaled s X) (Metric.Scaled s Y))
      ((scaledSumEquiv s X Y).symm i) ((scaledSumEquiv s X Y).symm j) =
    (s : ℝ) * (S * blockW X Y) i j := by
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    ← (scaledSumEquivSwap s X Y).symm.sum_comp, Equiv.symm_apply_apply,
    blockW_scaled_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

private lemma transpose_blockW_mul_transpose_scaled_apply {s : ℝ≥0ˣ} {X Y : Type*}
    [Fintype X] [Fintype Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) (i j : X ⊕ Y) :
    ((blockW (Metric.Scaled s X) (Metric.Scaled s Y))ᵀ *
        (S.reindex (scaledSumEquiv s X Y).symm (scaledSumEquivSwap s X Y).symm)ᵀ)
      ((scaledSumEquiv s X Y).symm i) ((scaledSumEquiv s X Y).symm j) =
    (s : ℝ) * ((blockW X Y)ᵀ * Sᵀ) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, ← (scaledSumEquivSwap s X Y).symm.sum_comp,
    Equiv.symm_apply_apply, blockW_scaled_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- Scaling all distances by $s \in \mathbb{R}_{\ge 0}^\times$ multiplies `matrixDistortion` by
$s$ (Section 4). -/
theorem matrixDistortion_scale_eq {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (s : ℝ≥0ˣ)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    matrixDistortion (Metric.Scaled s X) (Metric.Scaled s Y)
      (S.reindex (scaledSumEquiv s X Y).symm (scaledSumEquivSwap s X Y).symm) =
      (s : ℝ) * matrixDistortion X Y S := by
  let S' := S.reindex (scaledSumEquiv s X Y).symm (scaledSumEquivSwap s X Y).symm
  have hs : (0 : ℝ) ≤ (s : ℝ) := (s : ℝ≥0).coe_nonneg
  have hdiff : ∀ i j,
      diffMatrix (Metric.Scaled s X) (Metric.Scaled s Y) S'
        ((scaledSumEquiv s X Y).symm i) ((scaledSumEquiv s X Y).symm j) =
      (s : ℝ) * diffMatrix X Y S i j := by
    intro i j
    dsimp only [S']
    simp only [diffMatrix_def, Matrix.sub_apply, Matrix.add_apply,
      blockV_scaled_apply, mul_blockU_mul_transpose_scaled_apply,
      mul_blockW_scaled_apply, transpose_blockW_mul_transpose_scaled_apply]
    ring
  refine le_antisymm ?_ ?_
  · rw [matrixDistortion_def, entrywiseSupNorm_le_iff]
    intro i' j'
    obtain ⟨i, rfl⟩ := (scaledSumEquiv s X Y).symm.surjective i'
    obtain ⟨j, rfl⟩ := (scaledSumEquiv s X Y).symm.surjective j'
    rw [hdiff, abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_entrywiseSupNorm _ i j) hs
  · obtain ⟨i₀, j₀, hij₀⟩ := exists_abs_apply_eq_entrywiseSupNorm (diffMatrix X Y S)
    have hle := abs_apply_le_entrywiseSupNorm
      (diffMatrix (Metric.Scaled s X) (Metric.Scaled s Y) S')
      ((scaledSumEquiv s X Y).symm i₀) ((scaledSumEquiv s X Y).symm j₀)
    rw [← matrixDistortion_def, hdiff, abs_mul, abs_of_nonneg hs, hij₀, ← matrixDistortion_def]
      at hle
    exact hle

/-- Distance-scaling identity (Section 4): for $s \in \mathbb{R}_{\ge 0}^\times$ and $0 < c$,
evaluating the quadratic relaxation $\sigma_c$ on spaces rescaled by $s$ equals $\sigma_{c^s}$ on
the unscaled spaces. -/
theorem relaxObj_scale_eq {X Y : Type*} [Fintype X] [Fintype Y]
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (s : ℝ≥0ˣ) {c : ℝ} (hc : 0 < c)
    (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ) :
    relaxObj (Metric.Scaled s X) (Metric.Scaled s Y) c
      (S.reindex (scaledSumEquiv s X Y).symm (scaledSumEquivSwap s X Y).symm) =
      relaxObj X Y (c ^ (s : ℝ)) S := by
  have hpow : ∀ d : ℝ, c ^ ((s : ℝ) * d) = (c ^ (s : ℝ)) ^ d :=
    fun d ↦ Real.rpow_mul hc.le (s : ℝ) d
  have hV1 : ∀ a b,
      entrywisePow c (blockV (Metric.Scaled s X) (Metric.Scaled s Y))
        ((scaledSumEquiv s X Y).symm a) ((scaledSumEquiv s X Y).symm b) =
      entrywisePow (c ^ (s : ℝ)) (blockV X Y) a b := fun a b ↦ by
    simp [entrywisePow_apply, blockV_scaled_apply, hpow]
  have hV2 : ∀ a b,
      entrywisePow c (-blockV (Metric.Scaled s X) (Metric.Scaled s Y))
        ((scaledSumEquiv s X Y).symm a) ((scaledSumEquiv s X Y).symm b) =
      entrywisePow (c ^ (s : ℝ)) (-blockV X Y) a b := fun a b ↦ by
    simp [entrywisePow_apply, blockV_scaled_apply, ← mul_neg, hpow]
  have hU1 : ∀ a b,
      entrywisePow c (blockU (Metric.Scaled s X) (Metric.Scaled s Y))
        ((scaledSumEquivSwap s X Y).symm a) ((scaledSumEquivSwap s X Y).symm b) =
      entrywisePow (c ^ (s : ℝ)) (blockU X Y) a b := fun a b ↦ by
    simp [entrywisePow_apply, blockU_scaled_apply, hpow]
  have hU2 : ∀ a b,
      entrywisePow c (-blockU (Metric.Scaled s X) (Metric.Scaled s Y))
        ((scaledSumEquivSwap s X Y).symm a) ((scaledSumEquivSwap s X Y).symm b) =
      entrywisePow (c ^ (s : ℝ)) (-blockU X Y) a b := fun a b ↦ by
    simp [entrywisePow_apply, blockU_scaled_apply, ← mul_neg, hpow]
  have hW1 : ∀ a b,
      entrywisePow c (blockW (Metric.Scaled s X) (Metric.Scaled s Y))
        ((scaledSumEquivSwap s X Y).symm a) ((scaledSumEquiv s X Y).symm b) =
      entrywisePow (c ^ (s : ℝ)) (blockW X Y) a b := fun a b ↦ by
    simp [entrywisePow_apply, blockW_scaled_apply, hpow]
  have hW2 : ∀ a b,
      entrywisePow c (-blockW (Metric.Scaled s X) (Metric.Scaled s Y))
        ((scaledSumEquivSwap s X Y).symm a) ((scaledSumEquiv s X Y).symm b) =
      entrywisePow (c ^ (s : ℝ)) (-blockW X Y) a b := fun a b ↦ by
    simp [entrywisePow_apply, blockW_scaled_apply, ← mul_neg, hpow]
  simp only [relaxObj_def, frobInner_def, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.mul_apply, ← (scaledSumEquiv s X Y).symm.sum_comp,
    ← (scaledSumEquivSwap s X Y).symm.sum_comp, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, hV1, hV2, hU1, hU2, hW1, hW2]

private theorem rpow_add_rpow_neg_eq_two_iff {c t : ℝ} (hc : 1 < c) (ht : 0 ≤ t) :
    c ^ t + c ^ (-t) = 2 ↔ t = 0 := by
  have hc_pos : 0 < c := by linarith
  constructor
  · intro heq
    rw [Real.rpow_neg hc_pos.le] at heq
    have hx_pos : 0 < c ^ t := Real.rpow_pos_of_pos hc_pos t
    have hinv : c ^ t * (c ^ t)⁻¹ = 1 := mul_inv_cancel₀ hx_pos.ne'
    have hsq : (c ^ t - 1) ^ 2 = 0 := by nlinarith
    have hx1 : c ^ t = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    by_contra ht_ne
    have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht_ne)
    have hgt : 1 < c ^ t := Real.one_lt_rpow hc ht_pos
    linarith
  · rintro rfl; norm_num

private theorem two_le_rpow_add_rpow_neg_of_pos {c : ℝ} (hc_pos : 0 < c) (t : ℝ) :
    2 ≤ c ^ t + c ^ (-t) := by
  have hsq : 0 ≤ (c ^ t - 1) ^ 2 := sq_nonneg _
  have hx : 0 < c ^ t := Real.rpow_pos_of_pos hc_pos t
  have hinv : c ^ t * (c ^ t)⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  rw [Real.rpow_neg hc_pos.le]
  nlinarith

private theorem diffMatrix_isometry_eq_zero {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X ≃ᵢ Y) :
    diffMatrix X Y (mappingPairToMatrix (f, f.symm)) = 0 := by
  have hblk := diffMatrix_mappingPairToMatrix f f.symm
  ext (x | y) (x' | y')
  · simp [hblk.1, f.dist_eq]
  · rw [Matrix.zero_apply, hblk.2.1, ← f.dist_eq x (f.symm y'), f.apply_symm_apply, sub_self]
  · rw [Matrix.zero_apply, hblk.2.2.1, ← f.dist_eq (f.symm y) x', f.apply_symm_apply, sub_self]
  · simp [hblk.2.2.2, f.symm.dist_eq]

private theorem exists_isometry_of_diffMatrix_eq_zero {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [MetricSpace X] [MetricSpace Y]
    {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hR : R ∈ biMappingVertices X Y)
    (hdiff : diffMatrix X Y R = 0) :
    ∃ f : X ≃ᵢ Y, R = mappingPairToMatrix (f, f.symm) := by
  let fg := (mappingPairEquivBiMappingVertices X Y).symm ⟨R, hR⟩
  have hfg : mappingPairToMatrix fg = R := by
    rw [← mappingPairEquivBiMappingVertices_apply]
    exact congrArg Subtype.val
      ((mappingPairEquivBiMappingVertices X Y).apply_symm_apply ⟨R, hR⟩)
  rw [← hfg] at hdiff
  have hblk := diffMatrix_mappingPairToMatrix fg.1 fg.2
  have h1 : ∀ x x', dist (fg.1 x) (fg.1 x') = dist x x' := fun x x' ↦ by
    have h := congrFun (congrFun hdiff (Sum.inl x)) (Sum.inl x')
    rw [hblk.1, Matrix.zero_apply] at h; linarith
  have h2 : ∀ x y, dist (fg.1 x) y = dist x (fg.2 y) := fun x y ↦ by
    have h := congrFun (congrFun hdiff (Sum.inl x)) (Sum.inr y)
    rw [hblk.2.1, Matrix.zero_apply] at h; linarith
  have hleft : Function.LeftInverse fg.2 fg.1 := fun x ↦ by
    have hd := h2 x (fg.1 x); rw [dist_self, eq_comm] at hd; exact (dist_eq_zero.mp hd).symm
  have hright : Function.RightInverse fg.2 fg.1 := fun y ↦ by
    have hd := h2 (fg.2 y) y; rw [dist_self] at hd; exact dist_eq_zero.mp hd
  refine ⟨{ toEquiv := ⟨fg.1, fg.2, hleft, hright⟩, isometry_toFun := Isometry.of_dist_eq h1 }, ?_⟩
  rw [← hfg]; rfl

/-- Characterization of minimizers between isometric spaces (Section 4.1): if $e : X \simeq_i Y$
is an isometry between finite metric spaces and $c > 1$, then a vertex $\mathbf{R} \in
\mathcal{R}$ minimizes $\sigma_c$ on $\mathcal{R}$ if and only if $\mathbf{R} =
\mathrm{diag}(\mathbf{F}, \mathbf{F}^T)$ for an isometry $f : X \simeq_i Y$. -/
theorem argmin_relaxObj_eq_isometries_of_isometric {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) {c : ℝ} (hc : 1 < c) {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ}
    (hR : R ∈ biMappingVertices X Y) :
    IsMinOn (relaxObj X Y c) (biMappingVertices X Y) R ↔
      ∃ f : X ≃ᵢ Y, R = mappingPairToMatrix (f, f.symm) := by
  have hc_pos : 0 < c := by linarith
  have hR₀_mem : mappingPairToMatrix (e, e.symm) ∈ biMappingVertices X Y :=
    mappingPairToMatrix_mem_biMappingVertices _
  have hsq : (Fintype.card (X ⊕ Y) : ℝ) * ((Fintype.card (X ⊕ Y) : ℝ) * 2) =
      2 * (Fintype.card (X ⊕ Y) : ℝ) ^ 2 := by ring
  have hlow : ∀ M ∈ biMappingVertices X Y,
      2 * (Fintype.card (X ⊕ Y) : ℝ) ^ 2 ≤ oneNormRelaxObj X Y c M := by
    intro M _
    rw [oneNormRelaxObj_def, entrywiseOneNorm_def]
    have h2 : ∑ _i : X ⊕ Y, ∑ _j : X ⊕ Y, (2 : ℝ) ≤
        ∑ i : X ⊕ Y, ∑ j : X ⊕ Y,
          |(entrywisePow c (diffMatrix X Y M) + entrywisePow c (-diffMatrix X Y M)) i j| := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      simp only [Matrix.add_apply, entrywisePow_apply, Matrix.neg_apply]
      have hpos : 0 < c ^ diffMatrix X Y M i j + c ^ (-diffMatrix X Y M i j) :=
        add_pos (Real.rpow_pos_of_pos hc_pos _) (Real.rpow_pos_of_pos hc_pos _)
      rw [abs_of_pos hpos]
      exact two_le_rpow_add_rpow_neg_of_pos hc_pos _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    linarith
  have h_eq_iff : relaxObj X Y c R = 4 * (Fintype.card (X ⊕ Y) : ℝ) ^ 2 ↔
      diffMatrix X Y R = 0 := by
    have h1 := oneNormRelaxObj_eq_relaxObj_sub hc_pos hR
    rw [oneNormRelaxObj_def, entrywiseOneNorm_def] at h1
    have hterm : ∀ i j,
        2 ≤ |(entrywisePow c (diffMatrix X Y R) + entrywisePow c (-diffMatrix X Y R)) i j| := by
      intro i j
      simp only [Matrix.add_apply, entrywisePow_apply, Matrix.neg_apply]
      have hpos : 0 < c ^ diffMatrix X Y R i j + c ^ (-diffMatrix X Y R i j) :=
        add_pos (Real.rpow_pos_of_pos hc_pos _) (Real.rpow_pos_of_pos hc_pos _)
      rw [abs_of_pos hpos]
      exact two_le_rpow_add_rpow_neg_of_pos hc_pos _
    constructor
    · intro hval
      have hsum : ∑ _i : X ⊕ Y, ∑ _j : X ⊕ Y, (2 : ℝ) =
          ∑ i : X ⊕ Y, ∑ j : X ⊕ Y,
            |(entrywisePow c (diffMatrix X Y R) + entrywisePow c (-diffMatrix X Y R)) i j| := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith
      have hall2 := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        hterm i j)).mp hsum
      ext i j
      have hij := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hterm i j)).mp
        (hall2 i (Finset.mem_univ i)) j (Finset.mem_univ j)
      simp only [Matrix.add_apply, entrywisePow_apply, Matrix.neg_apply] at hij
      have hpos : 0 < c ^ diffMatrix X Y R i j + c ^ (-diffMatrix X Y R i j) :=
        add_pos (Real.rpow_pos_of_pos hc_pos _) (Real.rpow_pos_of_pos hc_pos _)
      rw [abs_of_pos hpos] at hij
      have habs2 : c ^ |diffMatrix X Y R i j| + c ^ (-|diffMatrix X Y R i j|) = 2 := by
        rcases le_total 0 (diffMatrix X Y R i j) with hd | hd
        · rw [abs_of_nonneg hd]; exact hij.symm
        · rw [abs_of_nonpos hd, neg_neg, add_comm]; exact hij.symm
      exact abs_eq_zero.mp ((rpow_add_rpow_neg_eq_two_iff hc (abs_nonneg _)).mp habs2)
    · intro hzero
      rw [hzero] at h1
      simp only [Matrix.add_apply, Matrix.zero_apply, neg_zero, entrywisePow_apply,
        Real.rpow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
      linear_combination -h1
  have hR₀_val : relaxObj X Y c (mappingPairToMatrix (e, e.symm)) =
      4 * (Fintype.card (X ⊕ Y) : ℝ) ^ 2 := by
    have h1 := oneNormRelaxObj_eq_relaxObj_sub hc_pos hR₀_mem
    rw [oneNormRelaxObj_def, diffMatrix_isometry_eq_zero e, entrywiseOneNorm_def] at h1
    simp only [Matrix.add_apply, Matrix.zero_apply, neg_zero, entrywisePow_apply,
      Real.rpow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    linear_combination -h1
  constructor
  · intro hmin
    have hle1 : relaxObj X Y c R ≤ relaxObj X Y c (mappingPairToMatrix (e, e.symm)) :=
      hmin hR₀_mem
    have h1 := oneNormRelaxObj_eq_relaxObj_sub hc_pos hR
    have hge1 := hlow R hR
    have heq4 : relaxObj X Y c R = 4 * (Fintype.card (X ⊕ Y) : ℝ) ^ 2 := by
      refine le_antisymm (hR₀_val ▸ hle1) ?_
      calc 4 * (Fintype.card (X ⊕ Y) : ℝ) ^ 2
          = 2 * (Fintype.card (X ⊕ Y) : ℝ) ^ 2 + 2 * (Fintype.card (X ⊕ Y) : ℝ) ^ 2 := by ring
        _ ≤ oneNormRelaxObj X Y c R + 2 * (Fintype.card (X ⊕ Y) : ℝ) ^ 2 :=
            add_le_add_left hge1 (2 * (Fintype.card (X ⊕ Y) : ℝ) ^ 2)
        _ = relaxObj X Y c R := by linear_combination h1
    exact exists_isometry_of_diffMatrix_eq_zero hR (h_eq_iff.mp heq4)
  · rintro ⟨f, rfl⟩ R' hR'
    have hval := h_eq_iff.mpr (diffMatrix_isometry_eq_zero f)
    have h1 := oneNormRelaxObj_eq_relaxObj_sub hc_pos hR'
    have hge1 := hlow R' hR'
    calc relaxObj X Y c (mappingPairToMatrix (f, f.symm))
        = 4 * (Fintype.card (X ⊕ Y) : ℝ) ^ 2 := hval
      _ = 2 * (Fintype.card (X ⊕ Y) : ℝ) ^ 2 + 2 * (Fintype.card (X ⊕ Y) : ℝ) ^ 2 := by ring
      _ ≤ oneNormRelaxObj X Y c R' + 2 * (Fintype.card (X ⊕ Y) : ℝ) ^ 2 :=
          add_le_add_left hge1 (2 * (Fintype.card (X ⊕ Y) : ℝ) ^ 2)
      _ = relaxObj X Y c R' := by linear_combination h1

/-- Consequence for isometric copies (Section 4.1): for every $c > 1$, the vertex minimizers of
$\sigma_c$ on $\mathcal{R}$ coincide with the vertex minimizers of `matrixDistortion` on
$\mathcal{R}$. -/
theorem argmin_relaxObj_eq_argmin_matrixDistortion_of_isometric {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [MetricSpace X] [MetricSpace Y] (e : X ≃ᵢ Y) {c : ℝ} (hc : 1 < c)
    {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ} (hR : R ∈ biMappingVertices X Y) :
    IsMinOn (relaxObj X Y c) (biMappingVertices X Y) R ↔
      IsMinOn (matrixDistortion X Y) (biMappingVertices X Y) R := by
  classical
  rw [argmin_relaxObj_eq_isometries_of_isometric e hc hR]
  have hR₀_mem : mappingPairToMatrix (e, e.symm) ∈ biMappingVertices X Y :=
    mappingPairToMatrix_mem_biMappingVertices _
  have hR₀_dis : matrixDistortion X Y (mappingPairToMatrix (e, e.symm)) = 0 := by
    rw [matrixDistortion_def, diffMatrix_isometry_eq_zero e, entrywiseSupNorm_def]; simp
  constructor
  · rintro ⟨f, rfl⟩ R' hR'
    have hdis : matrixDistortion X Y (mappingPairToMatrix (f, f.symm)) = 0 := by
      rw [matrixDistortion_def, diffMatrix_isometry_eq_zero f, entrywiseSupNorm_def]; simp
    rw [Set.mem_ofPred_eq, hdis]; exact entrywiseSupNorm_nonneg _
  · intro hmin
    have h0 : matrixDistortion X Y R = 0 :=
      le_antisymm (by rw [← hR₀_dis]; exact hmin hR₀_mem) (entrywiseSupNorm_nonneg _)
    have hdiff0 : diffMatrix X Y R = 0 := by
      ext i j
      have hij := abs_apply_le_entrywiseSupNorm (diffMatrix X Y R) i j
      rw [← matrixDistortion_def, h0] at hij
      exact abs_eq_zero.mp (le_antisymm hij (abs_nonneg _))
    exact exists_isometry_of_diffMatrix_eq_zero hR hdiff0

private theorem two_le_entrywiseFrobNormSq_sub_of_ne {X Y : Type*} [Fintype X] [Fintype Y]
    {R R' : Matrix (X ⊕ Y) (Y ⊕ X) ℝ}
    (hR : R ∈ biMappingVertices X Y) (hR' : R' ∈ biMappingVertices X Y) (hne : R ≠ R') :
    2 ≤ entrywiseFrobNormSq (R' - R) := by
  classical
  have hex : ∃ i j, R' i j ≠ R i j := by
    by_contra hall
    push Not at hall
    exact hne (Matrix.ext fun i j ↦ (hall i j).symm)
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  have hsum_row : ∑ j : Y ⊕ X, (R' i₀ j - R i₀ j) = 0 := by
    rw [Finset.sum_sub_distrib, hR'.1.2.2.2 i₀, hR.1.2.2.2 i₀, sub_self]
  have hex2 : ∃ j₁ ≠ j₀, R' i₀ j₁ ≠ R i₀ j₁ := by
    by_contra hall2
    push Not at hall2
    have hsingle : ∑ j : Y ⊕ X, (R' i₀ j - R i₀ j) = R' i₀ j₀ - R i₀ j₀ := by
      refine Finset.sum_eq_single j₀ (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j₀) h)
      exact sub_eq_zero.mpr (hall2 j hj)
    rw [hsum_row] at hsingle
    exact hij₀ (sub_eq_zero.mp hsingle.symm)
  obtain ⟨j₁, hjne, hij₁⟩ := hex2
  have hsq_unit : ∀ j, R' i₀ j ≠ R i₀ j → (R' i₀ j - R i₀ j) ^ 2 = 1 := by
    intro j hj
    rcases hR.2 i₀ j with h0 | h1 <;> rcases hR'.2 i₀ j with h0' | h1'
    · exact absurd (h0'.trans h0.symm) hj
    · rw [h1', h0]; norm_num
    · rw [h0', h1]; norm_num
    · exact absurd (h1'.trans h1.symm) hj
  rw [entrywiseFrobNormSq_def]
  have hrow_le : ∑ j : Y ⊕ X, (R' i₀ j - R i₀ j) ^ 2 ≤
      ∑ i : X ⊕ Y, ∑ j : Y ⊕ X, ((R' - R) i j) ^ 2 := by
    simp only [Matrix.sub_apply]
    exact Finset.single_le_sum (f := fun i : X ⊕ Y ↦ ∑ j : Y ⊕ X, (R' i j - R i j) ^ 2)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  have htwo_le : (R' i₀ j₀ - R i₀ j₀) ^ 2 + (R' i₀ j₁ - R i₀ j₁) ^ 2 ≤
      ∑ j : Y ⊕ X, (R' i₀ j - R i₀ j) ^ 2 := by
    rw [← Finset.sum_pair (f := fun j : Y ⊕ X ↦ (R' i₀ j - R i₀ j) ^ 2) hjne.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ ↦ sq_nonneg _)
  have h0_sq : (R' i₀ j₀ - R i₀ j₀) ^ 2 = 1 := hsq_unit j₀ hij₀
  have h1_sq : (R' i₀ j₁ - R i₀ j₁) ^ 2 = 1 := hsq_unit j₁ hij₁
  linarith

private theorem isVertexProj_of_entrywiseFrobNormSq_lt_half {X Y : Type*} [Fintype X] [Fintype Y]
    {R : Matrix (X ⊕ Y) (Y ⊕ X) ℝ}
    (hR : R ∈ biMappingVertices X Y) (S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ)
    (hclose : entrywiseFrobNormSq (S - R) < 1 / 2) :
    IsVertexProj X Y S R := by
  refine ⟨hR, fun R' hR' ↦ ?_⟩
  by_cases hne : R = R'
  · subst hne; exact le_rfl
  · have h2 := two_le_entrywiseFrobNormSq_sub_of_ne hR hR' hne
    have hdiff_le : (1 / 2) * entrywiseFrobNormSq (R - R') - 2 * entrywiseFrobNormSq (S - R) ≤
        entrywiseFrobNormSq (S - R') - entrywiseFrobNormSq (S - R) := by
      simp only [entrywiseFrobNormSq_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Matrix.sub_apply]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hsq : 0 ≤ (2 * (S i j - R i j) + (R i j - R' i j)) ^ 2 := sq_nonneg _
      have hid : S i j - R' i j = (S i j - R i j) + (R i j - R' i j) := by ring
      have hquad : ((S i j - R i j) + (R i j - R' i j)) ^ 2 =
          (1 / 2) * (2 * (S i j - R i j) + (R i j - R' i j)) ^ 2 +
            (1 / 2) * (R i j - R' i j) ^ 2 - (S i j - R i j) ^ 2 := by ring
      rw [hid]
      linarith [hsq]
    have hsymm : entrywiseFrobNormSq (R - R') = entrywiseFrobNormSq (R' - R) := by
      simp only [entrywiseFrobNormSq_def, Matrix.sub_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsymm] at hdiff_le
    linarith

/-- Projection recovery on isometric spaces (Section 4.1): if $\mathbf{S} \in \mathcal{S}$ has
squared Frobenius distance $< \frac{1}{2}$ to an isometric vertex $\mathbf{R} =
\mathrm{diag}(\mathbf{F}, \mathbf{F}^T)$, then $\mathbf{R}$ is a vertex projection of
$\mathbf{S}$ and achieves zero distortion (recovering $d_{\mathrm{GH}}(X, Y) = 0$). -/
theorem vertexProj_mem_argmin_of_isometric {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [DecidableEq X] [DecidableEq Y] [MetricSpace X] [MetricSpace Y]
    (f : X ≃ᵢ Y) {S : Matrix (X ⊕ Y) (Y ⊕ X) ℝ}
    (hclose : entrywiseFrobNormSq (S - mappingPairToMatrix (f, f.symm)) < 1 / 2) :
    IsVertexProj X Y S (mappingPairToMatrix (f, f.symm)) ∧
      IsMinOn (matrixDistortion X Y) (biMappingVertices X Y)
        (mappingPairToMatrix (f, f.symm)) := by
  have hR_mem : mappingPairToMatrix (f, f.symm) ∈ biMappingVertices X Y :=
    mappingPairToMatrix_mem_biMappingVertices _
  refine ⟨isVertexProj_of_entrywiseFrobNormSq_lt_half hR_mem S hclose, fun R' _ ↦ ?_⟩
  have hdis : matrixDistortion X Y (mappingPairToMatrix (f, f.symm)) = 0 := by
    rw [matrixDistortion_def, diffMatrix_isometry_eq_zero f, entrywiseSupNorm_def]; simp
  rw [Set.mem_ofPred_eq, hdis]
  exact entrywiseSupNorm_nonneg _

end NumericalProperties

end Papers.arxiv_2307_13660

end
