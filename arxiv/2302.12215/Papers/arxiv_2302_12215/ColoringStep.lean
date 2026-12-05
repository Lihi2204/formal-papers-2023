module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Bursics, Péter Komjáth, "A coloring
   of the plane without monochromatic right triangles", arXiv:2302.12215 (v1),
   https://arxiv.org/abs/2302.12215. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12215.SkolemDecomposition

/-!
# Successor-Stage Coloring and Curve Color Assignment

Single-stage extension of the planar coloring $f$ on $H_{\alpha+1} \setminus H_\alpha$ and the
curve color assignment $\phi$ on $\mathcal{E}_{\alpha+1} \setminus \mathcal{E}_\alpha$, together
with verification of conditions (6), (7), (12), coinfiniteness of
$f[H_{\alpha+1} \setminus H_\alpha]$, and Claim 3 ($\phi(e) \in [\omega]^\omega$ for all
$e \in \mathcal{E}_{\alpha+1} \setminus \mathcal{E}_\alpha$) from Balázs Bursics and Péter
Komjáth, `arXiv:2302.12215v1` (`main.tex`).

## Main declarations

* `Papers.arxiv_2302_12215.stepPointColor`: assigns colors on
  $H_{\alpha+1} \setminus H_\alpha$ by recursion along a countable enumeration, preserving `fPrev`
  outside $H_{\alpha+1} \setminus H_\alpha$.
* `Papers.arxiv_2302_12215.stepPointColor_of_notMem`: preservation of prior values outside
  $H_{\alpha+1} \setminus H_\alpha$.
* `Papers.arxiv_2302_12215.stepPointColor_injOn`: condition (6), injectivity of
  `stepPointColor` on $H_{\alpha+1} \setminus H_\alpha$.
* `Papers.arxiv_2302_12215.stepPointColor_mem_prev`: condition (7), $f(x) \in \phi(e)$ for
  $x \in H_{\alpha+1} \setminus H_\alpha$ lying on $e \in \mathcal{E}_\alpha$.
* `Papers.arxiv_2302_12215.stepPointColor_ne_perp_inter`: condition (12), avoidance of the
  disqualified color on `(perpLineThrough L x) ∩ D.points α`.
* `Papers.arxiv_2302_12215.stepPointColor_image_compl_infinite`: coinfiniteness of
  $f[H_{\alpha+1} \setminus H_\alpha]$ in $\mathbb{N}$.
* `Papers.arxiv_2302_12215.stepCurveAvail`,
  `Papers.arxiv_2302_12215.stepCurveAvail_circle_eq`,
  `Papers.arxiv_2302_12215.stepCurveAvail_line_eq`: definition and case characterizations of
  $\phi(e)$ for circles and lines in $\mathcal{E}_{\alpha+1} \setminus \mathcal{E}_\alpha$.
* `Papers.arxiv_2302_12215.stepCurveAvail_infinite`,
  `Papers.arxiv_2302_12215.stepCurveAvail_stepPointColor_infinite`: Claim 3, infiniteness of
  `stepCurveAvail` for every $e \in \mathcal{E}_{\alpha+1} \setminus \mathcal{E}_\alpha$.

## Source correspondence

* Source paper: Balázs Bursics and Péter Komjáth, *A coloring of the plane without monochromatic
  right triangles*, `arXiv:2302.12215v1` (`main.tex`):
  - Condition (12) and recursive coloring of $H_{\alpha+1} \setminus H_\alpha$ (`main.tex:272-290`):
    `stepPointColor`, `stepPointColor_injOn` ((6)), `stepPointColor_mem_prev` ((7)),
    `stepPointColor_ne_perp_inter` ((12)), `stepPointColor_image_compl_infinite`.
  - Recursive definition of $\phi$ on circuits and lines (`main.tex:292-330`):
    `stepCurveAvail`, `stepCurveAvail_circle_eq`, `stepCurveAvail_line_eq`.
  - Claim 3 (`main.tex:331-340`): `stepCurveAvail_infinite`,
    `stepCurveAvail_stepPointColor_infinite`.

## Formalization notes

* The recursive layer coloring (`main.tex:281`) indexes $H_{\alpha+1} \setminus H_\alpha$ via a
  countable injection into `ℕ` with gap-2 stepping, handling empty, finite, and countably
  infinite successor layers uniformly; see `Papers/arxiv_2302_12215/README.md`.
-/

public section

namespace Papers.arxiv_2302_12215

open EuclideanGeometry Set
open scoped Cardinal Ordinal

/-! ### Recursive point coloring on a successor layer -/

section PointColorStep

private def AllowedStepColor (D : PlanarSkolemDecomposition) (α : Ordinal.{0})
    (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ)
    (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    (lb : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (c : ℕ) : Prop :=
  lb ≤ c ∧
    (∀ e ∈ D.curves α, x ∈ e → c ∈ φPrev e) ∧
    (∀ L : Set (EuclideanSpace ℝ (Fin 2)), IsPlanarLine L → L ∈ D.curves α → x ∈ L →
      ∀ y ∈ perpLineThrough L x ∩ D.points α, c ≠ fPrev y)

private lemma exists_allowedStepColor (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ)
    (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    (hφ : ∀ e ∈ D.curves α, (φPrev e).Infinite)
    (lb : ℕ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ D.points (α + 1) \ D.points α) :
    ∃ c : ℕ, AllowedStepColor D α fPrev φPrev lb x c := by
  classical
  by_cases hex : ∃ e ∈ D.curves α, x ∈ e
  · obtain ⟨e, he_mem, hxe⟩ := hex
    by_cases hline : IsPlanarLine e ∧ ∃ y : EuclideanSpace ℝ (Fin 2),
        y ∈ perpLineThrough e x ∩ D.points α
    · obtain ⟨hL, y, hy⟩ := hline
      obtain ⟨c, hc_mem, hc_gt⟩ := (hφ e he_mem).exists_gt (max lb (fPrev y))
      refine ⟨c, ?_, ?_, ?_⟩
      · exact (le_max_left lb (fPrev y)).trans hc_gt.le
      · intro e' he' hxe'
        obtain rfl : e' = e :=
          D.at_most_one_curve_of_mem_succ_diff hα hx he' he_mem hxe' hxe
        exact hc_mem
      · intro L _ hL_mem hxL y' hy'
        obtain rfl : L = e :=
          D.at_most_one_curve_of_mem_succ_diff hα hx hL_mem he_mem hxL hxe
        have hy_eq : y' = y :=
          D.perpLineThrough_inter_points_subsingleton hα hx hL he_mem hxe hy' hy
        rw [hy_eq]
        exact ne_of_gt ((le_max_right lb (fPrev y)).trans_lt hc_gt)
    · obtain ⟨c, hc_mem, hc_gt⟩ := (hφ e he_mem).exists_gt lb
      refine ⟨c, hc_gt.le, ?_, ?_⟩
      · intro e' he' hxe'
        obtain rfl : e' = e :=
          D.at_most_one_curve_of_mem_succ_diff hα hx he' he_mem hxe' hxe
        exact hc_mem
      · intro L hL hL_mem hxL y hy
        obtain rfl : L = e :=
          D.at_most_one_curve_of_mem_succ_diff hα hx hL_mem he_mem hxL hxe
        exact False.elim (hline ⟨hL, y, hy⟩)
  · refine ⟨lb, le_rfl, ?_, ?_⟩
    · intro e he hxe
      exact False.elim (hex ⟨e, he, hxe⟩)
    · intro L _ hL_mem hxL _ _
      exact False.elim (hex ⟨L, hL_mem, hxL⟩)

private lemma exists_allowedStepColor_at (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ)
    (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    (hφ : ∀ e ∈ D.curves α, (φPrev e).Infinite)
    (idx : ↑(D.points (α + 1) \ D.points α) → ℕ) (n lb : ℕ)
    (h : ∃ x : ↑(D.points (α + 1) \ D.points α), idx x = n) :
    ∃ c : ℕ, ∃ x : ↑(D.points (α + 1) \ D.points α),
      idx x = n ∧ AllowedStepColor D α fPrev φPrev lb x.1 c := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨c, hc⟩ := exists_allowedStepColor D hα fPrev φPrev hφ lb x.2
  exact ⟨c, x, hx, hc⟩

private noncomputable def chooseLayerColor (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ)
    (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    (hφ : ∀ e ∈ D.curves α, (φPrev e).Infinite)
    (idx : ↑(D.points (α + 1) \ D.points α) → ℕ) (n lb : ℕ) : ℕ :=
  @dite _ (∃ x : ↑(D.points (α + 1) \ D.points α), idx x = n) (Classical.propDecidable _)
    (fun h ↦
      @Nat.find _ (Classical.decPred _)
        (exists_allowedStepColor_at D hα fPrev φPrev hφ idx n lb h))
    (fun _ ↦ lb)

private lemma le_chooseLayerColor (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ)
    (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    (hφ : ∀ e ∈ D.curves α, (φPrev e).Infinite)
    (idx : ↑(D.points (α + 1) \ D.points α) → ℕ) (n lb : ℕ) :
    lb ≤ chooseLayerColor D hα fPrev φPrev hφ idx n lb := by
  dsimp [chooseLayerColor]
  by_cases h : ∃ x : ↑(D.points (α + 1) \ D.points α), idx x = n
  · rw [dite_eq_left h]
    obtain ⟨_, _, hspec⟩ := @Nat.find_spec _ (Classical.decPred _)
      (exists_allowedStepColor_at D hα fPrev φPrev hφ idx n lb h)
    exact hspec.1
  · rw [dite_eq_right h]

private lemma chooseLayerColor_allowed (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ)
    (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    (hφ : ∀ e ∈ D.curves α, (φPrev e).Infinite)
    (idx : ↑(D.points (α + 1) \ D.points α) → ℕ) (hidx : Function.Injective idx)
    (x : ↑(D.points (α + 1) \ D.points α)) (n lb : ℕ) (hx : idx x = n) :
    AllowedStepColor D α fPrev φPrev lb x.1
      (chooseLayerColor D hα fPrev φPrev hφ idx n lb) := by
  have h : ∃ y : ↑(D.points (α + 1) \ D.points α), idx y = n := ⟨x, hx⟩
  dsimp [chooseLayerColor]
  rw [dite_eq_left h]
  obtain ⟨y, hy, hspec⟩ := @Nat.find_spec _ (Classical.decPred _)
    (exists_allowedStepColor_at D hα fPrev φPrev hφ idx n lb h)
  obtain rfl : y = x := hidx (hy.trans hx.symm)
  exact hspec

private noncomputable def layerColorSeq (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ)
    (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    (hφ : ∀ e ∈ D.curves α, (φPrev e).Infinite)
    (idx : ↑(D.points (α + 1) \ D.points α) → ℕ) : ℕ → ℕ
  | 0 => chooseLayerColor D hα fPrev φPrev hφ idx 0 0
  | n + 1 =>
      chooseLayerColor D hα fPrev φPrev hφ idx (n + 1)
        (layerColorSeq D hα fPrev φPrev hφ idx n + 2)

private lemma layerColorSeq_step_le (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ)
    (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    (hφ : ∀ e ∈ D.curves α, (φPrev e).Infinite)
    (idx : ↑(D.points (α + 1) \ D.points α) → ℕ) (n : ℕ) :
    layerColorSeq D hα fPrev φPrev hφ idx n + 2 ≤
      layerColorSeq D hα fPrev φPrev hφ idx (n + 1) := by
  rw [layerColorSeq]
  exact le_chooseLayerColor D hα fPrev φPrev hφ idx (n + 1)
    (layerColorSeq D hα fPrev φPrev hφ idx n + 2)

private lemma layerColorSeq_strictMono (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ)
    (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    (hφ : ∀ e ∈ D.curves α, (φPrev e).Infinite)
    (idx : ↑(D.points (α + 1) \ D.points α) → ℕ) :
    StrictMono (layerColorSeq D hα fPrev φPrev hφ idx) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hle := layerColorSeq_step_le D hα fPrev φPrev hφ idx n
  omega

private lemma layerColorSeq_allowed (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ)
    (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    (hφ : ∀ e ∈ D.curves α, (φPrev e).Infinite)
    (idx : ↑(D.points (α + 1) \ D.points α) → ℕ) (hidx : Function.Injective idx)
    (x : ↑(D.points (α + 1) \ D.points α)) :
    ∃ lb : ℕ, AllowedStepColor D α fPrev φPrev lb x.1
      (layerColorSeq D hα fPrev φPrev hφ idx (idx x)) := by
  cases hn : idx x with
  | zero =>
    exact ⟨0, chooseLayerColor_allowed D hα fPrev φPrev hφ idx hidx x 0 0 hn⟩
  | succ k =>
    exact ⟨layerColorSeq D hα fPrev φPrev hφ idx k + 2,
      chooseLayerColor_allowed D hα fPrev φPrev hφ idx hidx x (k + 1)
        (layerColorSeq D hα fPrev φPrev hφ idx k + 2) hn⟩

private lemma succ_notMem_range_layerColorSeq (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ)
    (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    (hφ : ∀ e ∈ D.curves α, (φPrev e).Infinite)
    (idx : ↑(D.points (α + 1) \ D.points α) → ℕ) (n : ℕ) :
    layerColorSeq D hα fPrev φPrev hφ idx n + 1 ∉
      Set.range (layerColorSeq D hα fPrev φPrev hφ idx) := by
  rintro ⟨k, hk⟩
  have hmono := layerColorSeq_strictMono D hα fPrev φPrev hφ idx
  rcases le_or_gt k n with hkn | hnk
  · have hle : layerColorSeq D hα fPrev φPrev hφ idx k ≤
        layerColorSeq D hα fPrev φPrev hφ idx n := hmono.monotone hkn
    omega
  · have hstep := layerColorSeq_step_le D hα fPrev φPrev hφ idx n
    have hle : layerColorSeq D hα fPrev φPrev hφ idx (n + 1) ≤
        layerColorSeq D hα fPrev φPrev hφ idx k := hmono.monotone (Nat.succ_le_of_lt hnk)
    omega

private noncomputable def succDiffEnum (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) : ↑(D.points (α + 1) \ D.points α) → ℕ :=
  @Classical.choose _ Function.Injective
    (have : Countable ↑(D.points (α + 1) \ D.points α) :=
      (D.points_succ_diff_countable hα).to_subtype
    Countable.exists_injective_nat _)

private lemma succDiffEnum_injective (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) : Function.Injective (succDiffEnum D hα) :=
  @Classical.choose_spec _ Function.Injective _

/-- Recursive point coloring on the successor difference $H_{\alpha+1} \setminus H_\alpha$,
extending `fPrev` outside $H_{\alpha+1} \setminus H_\alpha$ (falling back to `fPrev` if
`α < ω₁` or infiniteness of `φPrev` fails). -/
noncomputable def stepPointColor (D : PlanarSkolemDecomposition) (α : Ordinal.{0})
    (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ)
    (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  @dite _ (α < ω₁ ∧ ∀ e ∈ D.curves α, (φPrev e).Infinite) (Classical.propDecidable _)
    (fun h ↦
      @dite _ (x ∈ D.points (α + 1) \ D.points α) (Classical.propDecidable _)
        (fun hx ↦
          layerColorSeq D h.1 fPrev φPrev h.2 (succDiffEnum D h.1)
            (succDiffEnum D h.1 ⟨x, hx⟩))
        (fun _ ↦ fPrev x))
    (fun _ ↦ fPrev x)

/-- Outside $H_{\alpha+1} \setminus H_\alpha$, `stepPointColor` agrees with `fPrev`. -/
theorem stepPointColor_of_notMem (D : PlanarSkolemDecomposition) (α : Ordinal.{0})
    (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ) (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ D.points (α + 1) \ D.points α) :
    stepPointColor D α fPrev φPrev x = fPrev x := by
  dsimp [stepPointColor]
  by_cases h : α < ω₁ ∧ ∀ e ∈ D.curves α, (φPrev e).Infinite
  · rw [dite_eq_left h, dite_eq_right hx]
  · rw [dite_eq_right h]

private lemma stepPointColor_eq_seq (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ)
    (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    (hφ : ∀ e ∈ D.curves α, (φPrev e).Infinite)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ D.points (α + 1) \ D.points α) :
    stepPointColor D α fPrev φPrev x =
      layerColorSeq D hα fPrev φPrev hφ (succDiffEnum D hα)
        (succDiffEnum D hα ⟨x, hx⟩) := by
  dsimp [stepPointColor]
  rw [dite_eq_left ⟨hα, hφ⟩, dite_eq_left hx]

/-- `stepPointColor` is injective on $H_{\alpha+1} \setminus H_\alpha$. -/
theorem stepPointColor_injOn (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ)
    (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    (hφ : ∀ e ∈ D.curves α, (φPrev e).Infinite) :
    (D.points (α + 1) \ D.points α).InjOn (stepPointColor D α fPrev φPrev) := by
  intro x hx y hy hxy
  rw [stepPointColor_eq_seq D hα fPrev φPrev hφ hx,
    stepPointColor_eq_seq D hα fPrev φPrev hφ hy] at hxy
  have hmono := layerColorSeq_strictMono D hα fPrev φPrev hφ (succDiffEnum D hα)
  have hsub : (⟨x, hx⟩ : ↑(D.points (α + 1) \ D.points α)) = ⟨y, hy⟩ :=
    succDiffEnum_injective D hα (hmono.injective hxy)
  exact congrArg Subtype.val hsub

/-- If $x \in H_{\alpha+1} \setminus H_\alpha$ lies on $e \in \mathcal{E}_\alpha$, then
`stepPointColor D α fPrev φPrev x ∈ φPrev e`. -/
theorem stepPointColor_mem_prev (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ)
    (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    (hφ : ∀ e ∈ D.curves α, (φPrev e).Infinite)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ D.points (α + 1) \ D.points α)
    {e : Set (EuclideanSpace ℝ (Fin 2))} (he : e ∈ D.curves α) (hxe : x ∈ e) :
    stepPointColor D α fPrev φPrev x ∈ φPrev e := by
  rw [stepPointColor_eq_seq D hα fPrev φPrev hφ hx]
  obtain ⟨_, hall⟩ :=
    layerColorSeq_allowed D hα fPrev φPrev hφ (succDiffEnum D hα)
      (succDiffEnum_injective D hα) ⟨x, hx⟩
  exact hall.2.1 e he hxe

/-- If $x \in H_{\alpha+1} \setminus H_\alpha$ lies on a planar line $L \in \mathcal{E}_\alpha$
and $y \in (\mathrm{perpLineThrough}\; L\; x) \cap H_\alpha$, then
`stepPointColor D α fPrev φPrev x ≠ fPrev y`. -/
theorem stepPointColor_ne_perp_inter (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ)
    (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    (hφ : ∀ e ∈ D.curves α, (φPrev e).Infinite)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ D.points (α + 1) \ D.points α)
    {L : Set (EuclideanSpace ℝ (Fin 2))} (hL : IsPlanarLine L) (hL_mem : L ∈ D.curves α)
    (hxL : x ∈ L) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ perpLineThrough L x ∩ D.points α) :
    stepPointColor D α fPrev φPrev x ≠ fPrev y := by
  rw [stepPointColor_eq_seq D hα fPrev φPrev hφ hx]
  obtain ⟨_, hall⟩ :=
    layerColorSeq_allowed D hα fPrev φPrev hφ (succDiffEnum D hα)
      (succDiffEnum_injective D hα) ⟨x, hx⟩
  exact hall.2.2 L hL hL_mem hxL y hy

/-- The set of colors unused by `stepPointColor` on $H_{\alpha+1} \setminus H_\alpha$ is
infinite. -/
theorem stepPointColor_image_compl_infinite (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ)
    (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    (hφ : ∀ e ∈ D.curves α, (φPrev e).Infinite) :
    (stepPointColor D α fPrev φPrev '' (D.points (α + 1) \ D.points α))ᶜ.Infinite := by
  let s := fun n ↦ layerColorSeq D hα fPrev φPrev hφ (succDiffEnum D hα) n + 1
  have hs_inj : Function.Injective s := fun m n hmn ↦ by
    dsimp [s] at hmn
    exact (layerColorSeq_strictMono D hα fPrev φPrev hφ (succDiffEnum D hα)).injective
      (Nat.succ.inj hmn)
  have hs_sub : Set.range s ⊆
      (stepPointColor D α fPrev φPrev '' (D.points (α + 1) \ D.points α))ᶜ := by
    rintro _ ⟨n, rfl⟩ ⟨x, hx, hfx⟩
    rw [stepPointColor_eq_seq D hα fPrev φPrev hφ hx] at hfx
    exact succ_notMem_range_layerColorSeq D hα fPrev φPrev hφ (succDiffEnum D hα) n
      ⟨succDiffEnum D hα ⟨x, hx⟩, hfx⟩
  exact (Set.infinite_range_of_injective hs_inj).mono hs_sub

end PointColorStep

/-! ### Recursive curve color assignment on a successor layer -/

section CurveAvailStep

/-- Recursive available-color set $\phi(e)$ for $e \in \mathcal{E}_{\alpha+1} \setminus
\mathcal{E}_\alpha$ defined from the coloring `f` on stage $\alpha + 1$ (returning `Set.univ`
outside planar lines and circles). -/
noncomputable def stepCurveAvail (D : PlanarSkolemDecomposition) (α : Ordinal.{0})
    (f : EuclideanSpace ℝ (Fin 2) → ℕ) (e : Set (EuclideanSpace ℝ (Fin 2))) : Set ℕ :=
  @ite _ (IsPlanarCircle e) (Classical.propDecidable _)
    (@ite _ (∃ x ∈ e ∩ D.points α, ∃ y ∈ e ∩ D.points α, x ≠ y ∧ f x = f y)
      (Classical.propDecidable _)
      Set.univ
      (f '' (e ∩ D.points α))ᶜ)
    (@ite _ (IsPlanarLine e) (Classical.propDecidable _)
      (@ite _ (∃ y ∈ e ∩ D.points α, f y ∈ f '' (e ∩ (D.points (α + 1) \ D.points α)))
        (Classical.propDecidable _)
        ((f '' (e ∩ (D.points (α + 1) \ D.points α)))ᶜ ∪ (f '' (e ∩ D.points α)))
        (f '' (e ∩ D.points (α + 1)))ᶜ)
      Set.univ)

/-- Characterization of `stepCurveAvail` on a planar circle `C`. -/
theorem stepCurveAvail_circle_eq (D : PlanarSkolemDecomposition) (α : Ordinal.{0})
    (f : EuclideanSpace ℝ (Fin 2) → ℕ) {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsPlanarCircle C) :
    stepCurveAvail D α f C =
      @ite _ (∃ x ∈ C ∩ D.points α, ∃ y ∈ C ∩ D.points α, x ≠ y ∧ f x = f y)
        (Classical.propDecidable _)
        Set.univ
        (f '' (C ∩ D.points α))ᶜ := by
  dsimp [stepCurveAvail]
  split_ifs <;> rfl

/-- Characterization of `stepCurveAvail` on a planar line `L`. -/
theorem stepCurveAvail_line_eq (D : PlanarSkolemDecomposition) (α : Ordinal.{0})
    (f : EuclideanSpace ℝ (Fin 2) → ℕ) {L : Set (EuclideanSpace ℝ (Fin 2))}
    (hL : IsPlanarLine L) :
    stepCurveAvail D α f L =
      @ite _ (∃ y ∈ L ∩ D.points α, f y ∈ f '' (L ∩ (D.points (α + 1) \ D.points α)))
        (Classical.propDecidable _)
        ((f '' (L ∩ (D.points (α + 1) \ D.points α)))ᶜ ∪ (f '' (L ∩ D.points α)))
        (f '' (L ∩ D.points (α + 1)))ᶜ := by
  dsimp [stepCurveAvail]
  have hnotC : ¬ IsPlanarCircle L := fun hC ↦ hC.not_isPlanarLine hL
  split_ifs <;> rfl

/-- For every curve $e \in \mathcal{E}_{\alpha+1} \setminus \mathcal{E}_\alpha$
($\alpha < \omega_1$), if $f[H_{\alpha+1} \setminus H_\alpha]$ is coinfinite in $\mathbb{N}$,
then `stepCurveAvail D α f e` is infinite. -/
theorem stepCurveAvail_infinite (D : PlanarSkolemDecomposition) {α : Ordinal.{0}} (hα : α < ω₁)
    (f : EuclideanSpace ℝ (Fin 2) → ℕ)
    (hcoinf : (f '' (D.points (α + 1) \ D.points α))ᶜ.Infinite)
    {e : Set (EuclideanSpace ℝ (Fin 2))} (he : e ∈ D.curves (α + 1) \ D.curves α) :
    (stepCurveAvail D α f e).Infinite := by
  have he_pl : e ∈ planarCurves := D.curves_subset (add_one_lt_omega_one hα) he.1
  rcases mem_planarCurves_iff.mp he_pl with hL | hC
  · rw [stepCurveAvail_line_eq D α f hL]
    have hnew_sub : f '' (e ∩ (D.points (α + 1) \ D.points α)) ⊆
        f '' (D.points (α + 1) \ D.points α) :=
      Set.image_mono Set.inter_subset_right
    have hnew_coinf : (f '' (e ∩ (D.points (α + 1) \ D.points α)))ᶜ.Infinite :=
      hcoinf.mono (Set.compl_subset_compl.mpr hnew_sub)
    split_ifs
    · exact hnew_coinf.mono Set.subset_union_left
    · have hsub_pts : e ∩ D.points (α + 1) ⊆
          (e ∩ (D.points (α + 1) \ D.points α)) ∪ (e ∩ D.points α) := by
        rintro x ⟨hxL, hx1⟩
        by_cases hx0 : x ∈ D.points α
        · exact Or.inr ⟨hxL, hx0⟩
        · exact Or.inl ⟨hxL, hx1, hx0⟩
      have hfin_B : (f '' (e ∩ D.points α)).Finite :=
        (D.curves_succ_diff_line_inter_subsingleton hα he hL).finite.image f
      have hcompl_sub : (f '' (e ∩ (D.points (α + 1) \ D.points α)))ᶜ \ (f '' (e ∩ D.points α)) ⊆
          (f '' (e ∩ D.points (α + 1)))ᶜ := by
        rintro c ⟨hc1, hc2⟩ ⟨x, hx, rfl⟩
        rcases hsub_pts hx with hx_new | hx_old
        · exact hc1 (Set.mem_image_of_mem f hx_new)
        · exact hc2 (Set.mem_image_of_mem f hx_old)
      exact (hnew_coinf.sdiff hfin_B).mono hcompl_sub
  · rw [stepCurveAvail_circle_eq D α f hC]
    split_ifs
    · exact Set.infinite_univ
    · exact ((D.curves_succ_diff_circle_inter_finite hα he hC).image f).infinite_compl

/-- For every curve $e \in \mathcal{E}_{\alpha+1} \setminus \mathcal{E}_\alpha$
($\alpha < \omega_1$), the available-color set `stepCurveAvail` built from `stepPointColor` is
infinite whenever `φPrev` is infinite on $\mathcal{E}_\alpha$. -/
theorem stepCurveAvail_stepPointColor_infinite (D : PlanarSkolemDecomposition) {α : Ordinal.{0}}
    (hα : α < ω₁) (fPrev : EuclideanSpace ℝ (Fin 2) → ℕ)
    (φPrev : Set (EuclideanSpace ℝ (Fin 2)) → Set ℕ)
    (hφ : ∀ e ∈ D.curves α, (φPrev e).Infinite)
    {e : Set (EuclideanSpace ℝ (Fin 2))} (he : e ∈ D.curves (α + 1) \ D.curves α) :
    (stepCurveAvail D α (stepPointColor D α fPrev φPrev) e).Infinite :=
  stepCurveAvail_infinite D hα (stepPointColor D α fPrev φPrev)
    (stepPointColor_image_compl_infinite D hα fPrev φPrev hφ) he

end CurveAvailStep

end Papers.arxiv_2302_12215
