module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Trödler, J. Volec, J. Vybíral, "A tight
   lower bound on the minimal dispersion", arXiv:2311.10666, https://arxiv.org/abs/2311.10666,
   DOI: https://doi.org/10.1016/j.ejc.2024.103945. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.BoxIntegral.Box.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Dispersion, Minimal Dispersion, and Inverse Minimal Dispersion in the Unit Cube

This module develops the foundational definitions and properties of the dispersion of point sets in
the $d$-dimensional unit cube $[0, 1]^d$, the minimal dispersion $\mathrm{disp}^*(n, d)$, and its
inverse function $N(\varepsilon, d)$ from Section 1 (`lines 48–72`) of M. Trödler, J. Volec, and
J. Vybíral, *A tight lower bound on the minimal dispersion*, `arXiv:2311.10666`
(`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Unit cube and open unit sub-boxes**:
  - `Papers.«arxiv-2311.10666».unitCube`, `Papers.«arxiv-2311.10666».unitCube_def`,
    `Papers.«arxiv-2311.10666».mem_unitCube`, `Papers.«arxiv-2311.10666».isCompact_unitCube`,
    `Papers.«arxiv-2311.10666».zero_mem_unitCube`, `Papers.«arxiv-2311.10666».one_mem_unitCube`,
    `Papers.«arxiv-2311.10666».nonempty_unitCube`, `Papers.«arxiv-2311.10666».infinite_unitCube`.
  - `Papers.«arxiv-2311.10666».box_Ioo_def`, `Papers.«arxiv-2311.10666».mem_box_Ioo`,
    `Papers.«arxiv-2311.10666».IsUnitSubbox`, `Papers.«arxiv-2311.10666».isUnitSubbox_def`,
    `Papers.«arxiv-2311.10666».isUnitSubbox_iff`,
    `Papers.«arxiv-2311.10666».box_Icc_subset_unitCube`,
    `Papers.«arxiv-2311.10666».box_Ioo_subset_unitCube`.
  - `Papers.«arxiv-2311.10666».volume_real_Ioo`, `Papers.«arxiv-2311.10666».volume_real_Ioo_pos`,
    `Papers.«arxiv-2311.10666».IsUnitSubbox.volume_real_Ioo_le_one`.
- **Dispersion $\mathrm{disp}(X)$**:
  - `Papers.«arxiv-2311.10666».dispersion`, `Papers.«arxiv-2311.10666».dispersion_def`,
    `Papers.«arxiv-2311.10666».dispersion_nonneg`, `Papers.«arxiv-2311.10666».dispersion_le_one`,
    `Papers.«arxiv-2311.10666».dispersion_anti`,
    `Papers.«arxiv-2311.10666».le_dispersion_of_disjoint`,
    `Papers.«arxiv-2311.10666».not_disjoint_of_dispersion_lt`.
  - `Papers.«arxiv-2311.10666».dispersion_empty`, `Papers.«arxiv-2311.10666».dispersion_unitCube`,
    `Papers.«arxiv-2311.10666».dispersion_pos_of_finite`.
- **Minimal dispersion $\mathrm{disp}^*(n, d)$ and compactness attainment**:
  - `Papers.«arxiv-2311.10666».minDispersion`, `Papers.«arxiv-2311.10666».minDispersion_def`,
    `Papers.«arxiv-2311.10666».minDispersion_set_nonempty`,
    `Papers.«arxiv-2311.10666».minDispersion_nonneg`,
    `Papers.«arxiv-2311.10666».minDispersion_le_one`,
    `Papers.«arxiv-2311.10666».minDispersion_le_of_card_eq`,
    `Papers.«arxiv-2311.10666».minDispersion_zero`,
    `Papers.«arxiv-2311.10666».minDispersion_anti_left`,
    `Papers.«arxiv-2311.10666».exists_dispersion_eq_minDispersion`.
- **Inverse minimal dispersion $N(\varepsilon, d)$ and equivalence of definitions**:
  - `Papers.«arxiv-2311.10666».invMinDispersion`, `Papers.«arxiv-2311.10666».invMinDispersion_def`,
    `Papers.«arxiv-2311.10666».exists_finset_dispersion_le`,
    `Papers.«arxiv-2311.10666».invMinDispersion_eq_sInf_exists`,
    `Papers.«arxiv-2311.10666».exists_dispersion_le_card_eq_invMinDispersion`,
    `Papers.«arxiv-2311.10666».minDispersion_invMinDispersion_le`,
    `Papers.«arxiv-2311.10666».invMinDispersion_le_iff`,
    `Papers.«arxiv-2311.10666».lt_invMinDispersion_iff`.
- **Pigeonhole lower bounds via coordinate slabs**:
  - `Papers.«arxiv-2311.10666».slabBox`, `Papers.«arxiv-2311.10666».slabBox_lower`,
    `Papers.«arxiv-2311.10666».slabBox_upper`, `Papers.«arxiv-2311.10666».isUnitSubbox_slabBox`,
    `Papers.«arxiv-2311.10666».volume_real_Ioo_slabBox`,
    `Papers.«arxiv-2311.10666».disjoint_Ioo_slabBox`.
  - `Papers.«arxiv-2311.10666».one_div_succ_le_dispersion_of_card_eq`,
    `Papers.«arxiv-2311.10666».one_div_succ_le_minDispersion`,
    `Papers.«arxiv-2311.10666».one_div_sub_one_le_invMinDispersion`.

## Source correspondence

- Section 1 (`main.tex`, `lines 48–72`):
  - Unit cube $[0, 1]^d$ and axis-parallel open test boxes $B = \prod_{i=1}^d (a_i, b_i)$ with
    $0 \le a_i < b_i \le 1$ and volume $|B|$ (`lines 48–54`):
    `Papers.«arxiv-2311.10666».unitCube`, `Papers.«arxiv-2311.10666».IsUnitSubbox`,
    `Papers.«arxiv-2311.10666».volume_real_Ioo`.
  - Dispersion $\mathrm{disp}(X) = \sup_{B : B \cap X = \emptyset} |B|$ (`lines 50–55`):
    `Papers.«arxiv-2311.10666».dispersion`, `Papers.«arxiv-2311.10666».le_dispersion_of_disjoint`,
    `Papers.«arxiv-2311.10666».not_disjoint_of_dispersion_lt`.
  - Minimal dispersion $\mathrm{disp}^*(n, d) = \inf_{X \subset [0, 1]^d,\, \#X = n}
    \mathrm{disp}(X)$ and attainment of the infimum (`lines 58–61`):
    `Papers.«arxiv-2311.10666».minDispersion`,
    `Papers.«arxiv-2311.10666».exists_dispersion_eq_minDispersion`.
  - Inverse minimal dispersion $N(\varepsilon, d)$ and equivalence of its two formulas
    (`lines 62–67`, specifically `lines 64–65`): `Papers.«arxiv-2311.10666».invMinDispersion`,
    `Papers.«arxiv-2311.10666».invMinDispersion_eq_sInf_exists`,
    `Papers.«arxiv-2311.10666».exists_dispersion_le_card_eq_invMinDispersion`,
    `Papers.«arxiv-2311.10666».invMinDispersion_le_iff`,
    `Papers.«arxiv-2311.10666».lt_invMinDispersion_iff`.
  - Pigeonhole lower bounds $\mathrm{disp}^*(n, d) \ge \frac{1}{n + 1}$ and
    $N(\varepsilon, d) \ge \frac{1}{\varepsilon} - 1$ (`lines 71–72`):
    `Papers.«arxiv-2311.10666».one_div_succ_le_dispersion_of_card_eq`,
    `Papers.«arxiv-2311.10666».one_div_succ_le_minDispersion`,
    `Papers.«arxiv-2311.10666».one_div_sub_one_le_invMinDispersion`.
-/

public section

namespace Papers.arxiv_2311_10666

open BoxIntegral Filter MeasureTheory Set
open scoped Topology

/-! ### The unit cube $[0, 1]^d$ and open unit sub-boxes -/

/-- The closed $d$-dimensional unit cube $[0, 1]^d \subseteq \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) := Set.Icc 0 1

/-- Definitional expansion of `unitCube` as `Set.Icc 0 1`. -/
theorem unitCube_def (d : ℕ) : unitCube d = Set.Icc 0 1 := by rfl

@[simp, grind =]
theorem mem_unitCube {d : ℕ} {x : Fin d → ℝ} :
    x ∈ unitCube d ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  rw [unitCube_def, Set.mem_Icc, Pi.le_def, Pi.le_def, ← forall_and]
  rfl

/-- The unit cube $[0, 1]^d$ is compact. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := isCompact_Icc

/-- The origin belongs to $[0, 1]^d$. -/
theorem zero_mem_unitCube (d : ℕ) : (0 : Fin d → ℝ) ∈ unitCube d :=
  mem_unitCube.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- The all-ones vector belongs to $[0, 1]^d$. -/
theorem one_mem_unitCube (d : ℕ) : (1 : Fin d → ℝ) ∈ unitCube d :=
  mem_unitCube.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩

/-- The unit cube $[0, 1]^d$ is nonempty. -/
theorem nonempty_unitCube (d : ℕ) : (unitCube d).Nonempty := ⟨0, zero_mem_unitCube d⟩

/-- For $d \ge 1$, the unit cube $[0, 1]^d$ is infinite. -/
theorem infinite_unitCube {d : ℕ} (hd : 1 ≤ d) : (unitCube d).Infinite := by
  have hsub : (fun t : ℝ ↦ fun _ : Fin d ↦ t) '' Set.Icc (0 : ℝ) 1 ⊆ unitCube d := by
    rintro _ ⟨t, ht, rfl⟩
    exact mem_unitCube.mpr fun _ ↦ ht
  exact Set.Infinite.mono hsub
    ((Set.Icc_infinite (zero_lt_one' ℝ)).image fun _ _ _ _ hab ↦ congr_fun hab ⟨0, hd⟩)

/-- Definitional expansion of `Box.Ioo` as a coordinatewise product of open intervals. -/
theorem box_Ioo_def {ι : Type*} (B : Box ι) :
    Box.Ioo B = Set.pi Set.univ fun i ↦ Set.Ioo (B.lower i) (B.upper i) := rfl

@[local simp, local grind =]
theorem mem_box_Ioo {ι : Type*} {B : Box ι} {x : ι → ℝ} :
    x ∈ Box.Ioo B ↔ ∀ i, B.lower i < x i ∧ x i < B.upper i := by
  simp [box_Ioo_def]

/-- Predicate asserting that an axis-parallel box $B$ has corners satisfying
$0 \le a_i < b_i \le 1$ in every coordinate $i \in \mathrm{Fin}\, d$. -/
def IsUnitSubbox {d : ℕ} (B : Box (Fin d)) : Prop := 0 ≤ B.lower ∧ B.upper ≤ 1

/-- Definitional characterization of `IsUnitSubbox`. -/
theorem isUnitSubbox_def {d : ℕ} (B : Box (Fin d)) :
    IsUnitSubbox B ↔ 0 ≤ B.lower ∧ B.upper ≤ 1 := by rfl

@[simp, grind =]
theorem isUnitSubbox_iff {d : ℕ} {B : Box (Fin d)} :
    IsUnitSubbox B ↔ ∀ i, 0 ≤ B.lower i ∧ B.upper i ≤ 1 := by
  rw [isUnitSubbox_def, Pi.le_def, Pi.le_def, ← forall_and]
  rfl

/-- The closure `Box.Icc B` of a unit sub-box is contained in $[0, 1]^d$. -/
theorem box_Icc_subset_unitCube {d : ℕ} {B : Box (Fin d)} (hB : IsUnitSubbox B) :
    Box.Icc B ⊆ unitCube d :=
  Set.Icc_subset_Icc hB.1 hB.2

/-- The open box `Box.Ioo B` of a unit sub-box is contained in $[0, 1]^d$. -/
theorem box_Ioo_subset_unitCube {d : ℕ} {B : Box (Fin d)} (hB : IsUnitSubbox B) :
    Box.Ioo B ⊆ unitCube d :=
  B.Ioo_subset_Icc.trans (box_Icc_subset_unitCube hB)

/-- The Lebesgue volume of the open box $\prod_{i=1}^d (a_i, b_i)$ equals the product of its edge
lengths $\prod_{i=1}^d (b_i - a_i)$. -/
theorem volume_real_Ioo {d : ℕ} (B : Box (Fin d)) :
    MeasureTheory.volume.real (Box.Ioo B) = ∏ i : Fin d, (B.upper i - B.lower i) := by
  rw [MeasureTheory.measureReal_def, box_Ioo_def, Real.volume_pi_Ioo_toReal B.lower_le_upper]

/-- Every open box `Box.Ioo B` in $\mathbb{R}^d$ has strictly positive Lebesgue volume. -/
theorem volume_real_Ioo_pos {d : ℕ} (B : Box (Fin d)) :
    0 < MeasureTheory.volume.real (Box.Ioo B) := by
  rw [volume_real_Ioo]
  exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (B.lower_lt_upper i)

/-- Every open unit sub-box has Lebesgue volume at most $1$. -/
theorem IsUnitSubbox.volume_real_Ioo_le_one {d : ℕ} {B : Box (Fin d)} (hB : IsUnitSubbox B) :
    MeasureTheory.volume.real (Box.Ioo B) ≤ 1 := by
  rw [volume_real_Ioo]
  refine Finset.prod_le_one₀ (fun i _ ↦ (sub_pos.mpr (B.lower_lt_upper i)).le) fun i _ ↦ ?_
  have hi := isUnitSubbox_iff.mp hB i
  linarith

/-! ### Dispersion $\mathrm{disp}(X)$ -/

/-- The dispersion $\mathrm{disp}(X)$ of a subset $X \subseteq \mathbb{R}^d$ in the unit cube
$[0, 1]^d$, defined as the supremum of the Lebesgue volumes $|B|$ over all open axis-parallel boxes
$B = \prod_{i=1}^d (a_i, b_i)$ with $0 \le a_i < b_i \le 1$ that are disjoint from $X$. -/
noncomputable def dispersion (d : ℕ) (X : Set (Fin d → ℝ)) : ℝ :=
  sSup ((fun B : Box (Fin d) ↦ MeasureTheory.volume.real (Box.Ioo B)) ''
    {B : Box (Fin d) | IsUnitSubbox B ∧ Disjoint (Box.Ioo B) X})

/-- Definitional expansion of `dispersion`. -/
theorem dispersion_def (d : ℕ) (X : Set (Fin d → ℝ)) :
    dispersion d X =
      sSup ((fun B : Box (Fin d) ↦ MeasureTheory.volume.real (Box.Ioo B)) ''
        {B : Box (Fin d) | IsUnitSubbox B ∧ Disjoint (Box.Ioo B) X}) := by rfl

private lemma bddAbove_dispersion_image (d : ℕ) (X : Set (Fin d → ℝ)) :
    BddAbove ((fun B : Box (Fin d) ↦ MeasureTheory.volume.real (Box.Ioo B)) ''
      {B : Box (Fin d) | IsUnitSubbox B ∧ Disjoint (Box.Ioo B) X}) :=
  ⟨1, by rintro _ ⟨B, ⟨hB, _⟩, rfl⟩; exact hB.volume_real_Ioo_le_one⟩

/-- Dispersion is always nonnegative. -/
theorem dispersion_nonneg {d : ℕ} (X : Set (Fin d → ℝ)) : 0 ≤ dispersion d X := by
  rw [dispersion_def]
  exact Real.sSup_nonneg (by rintro _ ⟨B, _, rfl⟩; exact (volume_real_Ioo_pos B).le)

/-- Dispersion in the unit cube is bounded above by $1$. -/
theorem dispersion_le_one {d : ℕ} (X : Set (Fin d → ℝ)) : dispersion d X ≤ 1 := by
  rw [dispersion_def]
  exact Real.sSup_le (by rintro _ ⟨B, ⟨hB, _⟩, rfl⟩; exact hB.volume_real_Ioo_le_one) zero_le_one

/-- Any open unit sub-box disjoint from $X$ has volume at most $\mathrm{disp}(X)$. -/
theorem le_dispersion_of_disjoint {d : ℕ} {X : Set (Fin d → ℝ)} {B : Box (Fin d)}
    (hB : IsUnitSubbox B) (hdisj : Disjoint (Box.Ioo B) X) :
    MeasureTheory.volume.real (Box.Ioo B) ≤ dispersion d X :=
  le_csSup (bddAbove_dispersion_image d X) ⟨B, ⟨hB, hdisj⟩, rfl⟩

/-- Any open unit sub-box whose volume strictly exceeds $\mathrm{disp}(X)$ must intersect $X$. -/
theorem not_disjoint_of_dispersion_lt {d : ℕ} {X : Set (Fin d → ℝ)} {B : Box (Fin d)}
    (hB : IsUnitSubbox B) (hlt : dispersion d X < MeasureTheory.volume.real (Box.Ioo B)) :
    (Box.Ioo B ∩ X).Nonempty :=
  Set.not_disjoint_iff_nonempty_inter.mp fun hdisj ↦
    (not_le_of_gt hlt) (le_dispersion_of_disjoint hB hdisj)

/-- Dispersion is antitone with respect to set inclusion: enlarging $X$ shrinks the family of empty
boxes and therefore cannot increase dispersion. -/
theorem dispersion_anti {d : ℕ} {X Y : Set (Fin d → ℝ)} (hXY : X ⊆ Y) :
    dispersion d Y ≤ dispersion d X := by
  rw [dispersion_def]
  exact Real.sSup_le
    (by rintro _ ⟨B, ⟨hB, hdisj⟩, rfl⟩; exact le_dispersion_of_disjoint hB (hdisj.mono_right hXY))
    (dispersion_nonneg X)

/-- The dispersion of the empty set in $[0, 1]^d$ equals $1$. -/
theorem dispersion_empty (d : ℕ) : dispersion d ∅ = 1 := by
  refine le_antisymm (dispersion_le_one ∅) ?_
  let B : Box (Fin d) := ⟨0, 1, fun _ ↦ zero_lt_one⟩
  have hvol : MeasureTheory.volume.real (Box.Ioo B) = 1 := by simp [B, volume_real_Ioo]
  exact hvol ▸ le_dispersion_of_disjoint ⟨le_rfl, le_rfl⟩ (Set.disjoint_empty _)

/-- The dispersion of the full unit cube $[0, 1]^d$ equals $0$. -/
theorem dispersion_unitCube (d : ℕ) : dispersion d (unitCube d) = 0 := by
  refine le_antisymm ?_ (dispersion_nonneg (unitCube d))
  rw [dispersion_def]
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨B, ⟨hB, hdisj⟩, rfl⟩
  let x : Fin d → ℝ := fun i ↦ (B.lower i + B.upper i) / 2
  have hxB : x ∈ Box.Ioo B := mem_box_Ioo.mpr fun i ↦ by
    have hlt := B.lower_lt_upper i
    exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  exact False.elim (Set.disjoint_left.mp hdisj hxB (box_Ioo_subset_unitCube hB hxB))

/-- For $d \ge 1$, every finite point set $X \subseteq \mathbb{R}^d$ has strictly positive
dispersion. -/
theorem dispersion_pos_of_finite {d : ℕ} (hd : 1 ≤ d) {X : Set (Fin d → ℝ)} (hX : X.Finite) :
    0 < dispersion d X := by
  let i₀ : Fin d := ⟨0, hd⟩
  let S : Set ℝ := (fun x : Fin d → ℝ ↦ x i₀) '' X
  have hS_fin : S.Finite := hX.image _
  obtain ⟨t, ht_Ioo, ht_notMem⟩ := ((Set.Ioo_infinite (zero_lt_one' ℝ)).sdiff hS_fin).nonempty
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_Ioo.sdiff hS_fin.isClosed) t ⟨ht_Ioo, ht_notMem⟩
  have ha_mem : t - δ / 2 ∈ Metric.ball t δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hb_mem : t + δ / 2 ∈ Metric.ball t δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have ha_in := (hball ha_mem).1
  have hb_in := (hball hb_mem).1
  let B : Box (Fin d) :=
    { lower := fun i ↦ if i = i₀ then t - δ / 2 else 0
      upper := fun i ↦ if i = i₀ then t + δ / 2 else 1
      lower_lt_upper := fun i ↦ by
        split_ifs
        · linarith
        · exact zero_lt_one }
  have hB_unit : IsUnitSubbox B := isUnitSubbox_iff.mpr fun i ↦ by
    dsimp [B]
    split_ifs
    · exact ⟨ha_in.1.le, hb_in.2.le⟩
    · exact ⟨le_rfl, le_rfl⟩
  have hB_disj : Disjoint (Box.Ioo B) X := Set.disjoint_left.mpr fun x hxB hxX ↦ by
    have hx_i₀ : t - δ / 2 < x i₀ ∧ x i₀ < t + δ / 2 := by simpa [B] using mem_box_Ioo.mp hxB i₀
    have hx_ball : x i₀ ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    exact (hball hx_ball).2 ⟨x, hxX, rfl⟩
  exact (volume_real_Ioo_pos B).trans_le (le_dispersion_of_disjoint hB_unit hB_disj)

/-! ### Minimal dispersion $\mathrm{disp}^*(n, d)$ and compactness attainment -/

/-- The minimal dispersion $\mathrm{disp}^*(n, d) = \inf_{X \subseteq [0, 1]^d,\, \#X = n}
\mathrm{disp}(X)$ over all $n$-element subsets of the $d$-dimensional unit cube. -/
noncomputable def minDispersion (n d : ℕ) : ℝ :=
  sInf ((fun X : Finset (Fin d → ℝ) ↦ dispersion d (X : Set (Fin d → ℝ))) ''
    {X : Finset (Fin d → ℝ) | (X : Set (Fin d → ℝ)) ⊆ unitCube d ∧ X.card = n})

/-- Definitional expansion of `minDispersion`. -/
theorem minDispersion_def (n d : ℕ) :
    minDispersion n d =
      sInf ((fun X : Finset (Fin d → ℝ) ↦ dispersion d (X : Set (Fin d → ℝ))) ''
        {X : Finset (Fin d → ℝ) | (X : Set (Fin d → ℝ)) ⊆ unitCube d ∧ X.card = n}) := by rfl

/-- For $d \ge 1$ and every $n \in \mathbb{N}$, there exists at least one $n$-element subset of
$[0, 1]^d$. -/
theorem minDispersion_set_nonempty {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    {X : Finset (Fin d → ℝ) | (X : Set (Fin d → ℝ)) ⊆ unitCube d ∧ X.card = n}.Nonempty :=
  (infinite_unitCube hd).exists_subset_card_eq n

private lemma bddBelow_minDispersion_image (n d : ℕ) :
    BddBelow ((fun X : Finset (Fin d → ℝ) ↦ dispersion d (X : Set (Fin d → ℝ))) ''
      {X : Finset (Fin d → ℝ) | (X : Set (Fin d → ℝ)) ⊆ unitCube d ∧ X.card = n}) :=
  ⟨0, by rintro _ ⟨X, _, rfl⟩; exact dispersion_nonneg _⟩

private lemma exists_finset_superset_unitCube {d n : ℕ} (hd : 1 ≤ d) {S : Finset (Fin d → ℝ)}
    (hS : (S : Set (Fin d → ℝ)) ⊆ unitCube d) (hcard : S.card ≤ n) :
    ∃ X : Finset (Fin d → ℝ),
      S ⊆ X ∧ (X : Set (Fin d → ℝ)) ⊆ unitCube d ∧ X.card = n := by
  classical
  obtain ⟨T, hT_sub, hT_card⟩ :=
    ((infinite_unitCube hd).sdiff S.finite_toSet).exists_subset_card_eq (n - S.card)
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun _ hxS hxT ↦ (hT_sub hxT).2 hxS
  refine ⟨S ∪ T, Finset.subset_union_left, ?_, ?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset hS fun _ hxT ↦ (hT_sub hxT).1
  · rw [Finset.card_union_of_disjoint hdisj, hT_card, Nat.add_sub_of_le hcard]

/-- Minimal dispersion is always nonnegative. -/
theorem minDispersion_nonneg (n d : ℕ) : 0 ≤ minDispersion n d := by
  rw [minDispersion_def]
  exact Real.sInf_nonneg (by rintro _ ⟨X, _, rfl⟩; exact dispersion_nonneg _)

/-- Any $n$-element subset $X \subseteq [0, 1]^d$ bounds $\mathrm{disp}^*(n, d)$ from above. -/
theorem minDispersion_le_of_card_eq {d n : ℕ} {X : Finset (Fin d → ℝ)}
    (hsub : (X : Set (Fin d → ℝ)) ⊆ unitCube d) (hcard : X.card = n) :
    minDispersion n d ≤ dispersion d (X : Set (Fin d → ℝ)) :=
  csInf_le (bddBelow_minDispersion_image n d) ⟨X, ⟨hsub, hcard⟩, rfl⟩

/-- Minimal dispersion is at most $1$. -/
theorem minDispersion_le_one (n d : ℕ) : minDispersion n d ≤ 1 := by
  rw [minDispersion_def]
  let S := {X : Finset (Fin d → ℝ) | (X : Set (Fin d → ℝ)) ⊆ unitCube d ∧ X.card = n}
  rcases S.eq_empty_or_nonempty with hemp | ⟨X, hX⟩
  · simp [S, hemp]
  · exact (csInf_le (bddBelow_minDispersion_image n d) ⟨X, hX, rfl⟩).trans (dispersion_le_one _)

private lemma tendsto_volume_real_Ioo_of_tendsto {d : ℕ} {B : Box (Fin d)} {J : ℕ → Box (Fin d)}
    (hl : Tendsto (Box.lower ∘ J) atTop (𝓝 B.lower))
    (hu : Tendsto (Box.upper ∘ J) atTop (𝓝 B.upper)) :
    Tendsto (fun r ↦ MeasureTheory.volume.real (Box.Ioo (J r))) atTop
      (𝓝 (MeasureTheory.volume.real (Box.Ioo B))) := by
  simp_rw [volume_real_Ioo]
  have hcoord : ∀ s : Finset (Fin d),
      Tendsto (fun r ↦ ∏ i ∈ s, ((J r).upper i - (J r).lower i)) atTop
        (𝓝 (∏ i ∈ s, (B.upper i - B.lower i))) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp_rw [Finset.prod_cons]
      exact ((tendsto_pi_nhds.mp hu a).sub (tendsto_pi_nhds.mp hl a)).mul ih
  exact hcoord Finset.univ

/-- **Compactness attainment for minimal dispersion**: for $d \ge 1$ and every $n \in \mathbb{N}$,
the infimum defining $\mathrm{disp}^*(n, d)$ is attained by some $n$-element subset
$X \subseteq [0, 1]^d$. -/
theorem exists_dispersion_eq_minDispersion {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∃ X : Finset (Fin d → ℝ),
      (X : Set (Fin d → ℝ)) ⊆ unitCube d ∧ X.card = n ∧
        dispersion d (X : Set (Fin d → ℝ)) = minDispersion n d := by
  classical
  have hne_img : ((fun X : Finset (Fin d → ℝ) ↦ dispersion d (X : Set (Fin d → ℝ))) ''
      {X : Finset (Fin d → ℝ) | (X : Set (Fin d → ℝ)) ⊆ unitCube d ∧ X.card = n}).Nonempty :=
    (minDispersion_set_nonempty hd n).image _
  have hex_seq : ∀ m : ℕ, ∃ X : Finset (Fin d → ℝ),
      (X : Set (Fin d → ℝ)) ⊆ unitCube d ∧ X.card = n ∧
        dispersion d (X : Set (Fin d → ℝ)) ≤ minDispersion n d + 1 / ((m : ℝ) + 1) := fun m ↦ by
    have hlt : minDispersion n d < minDispersion n d + 1 / ((m : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨_, ⟨X, ⟨hX_sub, hX_card⟩, rfl⟩, hX_lt⟩ := exists_lt_of_csInf_lt hne_img hlt
    exact ⟨X, hX_sub, hX_card, hX_lt.le⟩
  choose Xseq hX_sub hX_card hX_disp using hex_seq
  let e : ∀ m : ℕ, Fin n ≃ Xseq m := fun m ↦
    (Fintype.equivFinOfCardEq (by simpa using hX_card m)).symm
  let p : ℕ → Fin n → Fin d → ℝ := fun m i ↦ (e m i : Fin d → ℝ)
  have hp_range : ∀ m : ℕ, Set.range (p m) = (Xseq m : Set (Fin d → ℝ)) := fun m ↦ by
    ext x
    exact ⟨by rintro ⟨i, rfl⟩; exact (e m i).2, fun hx ↦ ⟨(e m).symm ⟨x, hx⟩, by simp [p]⟩⟩
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin n ↦ unitCube d) :=
    isCompact_univ_pi fun _ ↦ isCompact_unitCube d
  obtain ⟨q, hq_mem, φ, hφ_mono, hφ_tendsto⟩ := hK.tendsto_subseq fun m i _ ↦ hX_sub m (e m i).2
  let S : Finset (Fin d → ℝ) := Finset.univ.image q
  have hS_sub : (S : Set (Fin d → ℝ)) ⊆ unitCube d := by
    rintro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hq_mem i trivial
  have hS_card : S.card ≤ n := by simpa using (Finset.card_image_le (f := q) (s := Finset.univ))
  have hS_disp : dispersion d (S : Set (Fin d → ℝ)) ≤ minDispersion n d := by
    rw [dispersion_def]
    refine Real.sSup_le ?_ (minDispersion_nonneg n d)
    rintro _ ⟨B, ⟨hB_unit, hB_disj⟩, rfl⟩
    obtain ⟨J, hJ_sub, hJ_lower, hJ_upper⟩ := B.exists_seq_mono_tendsto
    have hJr_le : ∀ r : ℕ, MeasureTheory.volume.real (Box.Ioo (J r)) ≤ minDispersion n d := by
      intro r
      have hJr_unit : IsUnitSubbox (J r) := by
        have hsub := (hJ_sub r).trans (box_Ioo_subset_unitCube hB_unit)
        exact ⟨(Set.mem_Icc.mp (hsub (J r).lower_mem_Icc)).1,
          (Set.mem_Icc.mp (hsub (J r).upper_mem_Icc)).2⟩
      have hev : ∀ᶠ k in atTop, ∀ i : Fin n, p (φ k) i ∉ Box.Icc (J r) := by
        rw [Filter.eventually_all]
        intro i
        have hqi_mem : q i ∈ (S : Set (Fin d → ℝ)) :=
          Finset.mem_coe.mpr (Finset.mem_image_of_mem q (Finset.mem_univ i))
        have hqi_not : q i ∈ (Box.Icc (J r))ᶜ :=
          fun hmem ↦ Set.disjoint_left.mp hB_disj (hJ_sub r hmem) hqi_mem
        exact (tendsto_pi_nhds.mp hφ_tendsto i).eventually
          (isClosed_Icc.isOpen_compl.mem_nhds hqi_not)
      have hev_bound : ∀ᶠ k in atTop, MeasureTheory.volume.real (Box.Ioo (J r)) ≤
          minDispersion n d + 1 / ((φ k : ℝ) + 1) := hev.mono fun k hk ↦ by
        have hdisj_k : Disjoint (Box.Ioo (J r)) (Xseq (φ k) : Set (Fin d → ℝ)) := by
          rw [← hp_range (φ k), Set.disjoint_right]
          rintro _ ⟨i, rfl⟩ hx_mem
          exact hk i ((J r).Ioo_subset_Icc hx_mem)
        exact (le_dispersion_of_disjoint hJr_unit hdisj_k).trans (hX_disp (φ k))
      have hrhs_tendsto :
          Tendsto (fun k : ℕ ↦ minDispersion n d + 1 / ((φ k : ℝ) + 1)) atTop
            (𝓝 (minDispersion n d)) := by
        simpa [Function.comp_def, add_zero] using
          tendsto_const_nhds.add
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_tendsto hev_bound
    exact le_of_tendsto' (tendsto_volume_real_Ioo_of_tendsto hJ_lower hJ_upper) hJr_le
  obtain ⟨X, hSX, hX_cube, hX_card_eq⟩ := exists_finset_superset_unitCube hd hS_sub hS_card
  exact ⟨X, hX_cube, hX_card_eq, le_antisymm
    ((dispersion_anti (Finset.coe_subset.mpr hSX)).trans hS_disp)
    (minDispersion_le_of_card_eq hX_cube hX_card_eq)⟩

/-- For $d \ge 1$, the minimal dispersion of $0$-point subsets of $[0, 1]^d$ is $1$. -/
theorem minDispersion_zero {d : ℕ} (hd : 1 ≤ d) : minDispersion 0 d = 1 := by
  obtain ⟨X, _, hcard, hdisp⟩ := exists_dispersion_eq_minDispersion hd 0
  rw [Finset.card_eq_zero.mp hcard, Finset.coe_empty, dispersion_empty] at hdisp
  exact hdisp.symm

/-- Minimal dispersion is antitone in the number of points $n$ when $d \ge 1$. -/
theorem minDispersion_anti_left {d m n : ℕ} (hd : 1 ≤ d) (hmn : m ≤ n) :
    minDispersion n d ≤ minDispersion m d := by
  obtain ⟨Xm, hXm_sub, hXm_card, hXm_disp⟩ := exists_dispersion_eq_minDispersion hd m
  obtain ⟨Xn, hXmn, hXn_sub, hXn_card⟩ :=
    exists_finset_superset_unitCube hd hXm_sub (hXm_card.trans_le hmn)
  exact (minDispersion_le_of_card_eq hXn_sub hXn_card).trans
    ((dispersion_anti (Finset.coe_subset.mpr hXmn)).trans_eq hXm_disp)

/-! ### Inverse minimal dispersion $N(\varepsilon, d)$ and equivalence of both formulas -/

/-- The inverse function of minimal dispersion $N(\varepsilon, d) = \min\{n \in \mathbb{N} :
\mathrm{disp}^*(n, d) \le \varepsilon\}$. -/
noncomputable def invMinDispersion (ε : ℝ) (d : ℕ) : ℕ :=
  sInf {n : ℕ | minDispersion n d ≤ ε}

/-- Definitional expansion of `invMinDispersion`. -/
theorem invMinDispersion_def (ε : ℝ) (d : ℕ) :
    invMinDispersion ε d = sInf {n : ℕ | minDispersion n d ≤ ε} := by rfl

/-- **Finite uniform-grid upper bound**: for any dimension $d$ and any $\varepsilon > 0$, there
exists a finite subset $X \subseteq [0, 1]^d$ with $\mathrm{disp}(X) \le \varepsilon$. -/
theorem exists_finset_dispersion_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : Finset (Fin d → ℝ),
      (X : Set (Fin d → ℝ)) ⊆ unitCube d ∧ dispersion d (X : Set (Fin d → ℝ)) ≤ ε := by
  classical
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ε)
  let m : ℕ := max k₀ 2
  have hm_ge_two : 2 ≤ m := le_max_right k₀ 2
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_inv_le : 1 / (m : ℝ) ≤ ε := by
    have hlt : 1 / ε < (m : ℝ) := hk₀.trans_le (by exact_mod_cast le_max_left k₀ 2)
    rw [div_le_iff₀ hm_pos]
    exact ((div_lt_iff₀ hε).mp hlt).le.trans_eq (mul_comm _ _)
  let grid1D : Finset ℝ := (Finset.Icc 1 (m - 1)).image fun k : ℕ ↦ (k : ℝ) / m
  let G : Finset (Fin d → ℝ) := Fintype.piFinset fun _ : Fin d ↦ grid1D
  have hG_sub : (G : Set (Fin d → ℝ)) ⊆ unitCube d := fun x hx ↦ mem_unitCube.mpr fun i ↦ by
    rcases Finset.mem_image.mp (Fintype.mem_piFinset.mp hx i) with ⟨k, hk, hxk⟩
    rw [← hxk]
    have hk_le : (k : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hk).2.trans (Nat.sub_le m 1)
    exact ⟨by positivity, (div_le_one hm_pos).mpr hk_le⟩
  refine ⟨G, hG_sub, (Real.sSup_le ?_ (by positivity)).trans hm_inv_le⟩
  rintro _ ⟨B, ⟨hB_unit, hB_disj⟩, rfl⟩
  dsimp only
  by_cases hshort : ∃ i₀ : Fin d, B.upper i₀ - B.lower i₀ ≤ 1 / (m : ℝ)
  · obtain ⟨i₀, hi₀⟩ := hshort
    rw [volume_real_Ioo, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest_le : ∏ i ∈ Finset.univ.erase i₀, (B.upper i - B.lower i) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun i _ ↦ (sub_pos.mpr (B.lower_lt_upper i)).le) fun i _ ↦ ?_
      have hi := isUnitSubbox_iff.mp hB_unit i
      linarith
    have hrest_nonneg : 0 ≤ ∏ i ∈ Finset.univ.erase i₀, (B.upper i - B.lower i) :=
      Finset.prod_nonneg fun i _ ↦ (sub_pos.mpr (B.lower_lt_upper i)).le
    exact (mul_le_mul hi₀ hrest_le hrest_nonneg (by positivity)).trans_eq (mul_one _)
  · push Not at hshort
    let kFn : Fin d → ℕ := fun i ↦ ⌊B.lower i * (m : ℝ)⌋₊ + 1
    let x : Fin d → ℝ := fun i ↦ (kFn i : ℝ) / m
    have hk_bounds : ∀ i : Fin d,
        1 ≤ kFn i ∧ kFn i ≤ m - 1 ∧ B.lower i < x i ∧ x i < B.upper i := fun i ↦ by
      have hbi := isUnitSubbox_iff.mp hB_unit i
      have hlen : 1 < (B.upper i - B.lower i) * (m : ℝ) := (div_lt_iff₀ hm_pos).mp (hshort i)
      have hfloor_le : (⌊B.lower i * (m : ℝ)⌋₊ : ℝ) ≤ B.lower i * (m : ℝ) :=
        Nat.floor_le (mul_nonneg hbi.1 hm_pos.le)
      have hlt_succ : B.lower i * (m : ℝ) < (kFn i : ℝ) := by
        simpa [kFn] using Nat.lt_floor_add_one (B.lower i * (m : ℝ))
      have hsucc_lt_up : (kFn i : ℝ) < B.upper i * (m : ℝ) := by
        have hcast : (kFn i : ℝ) = (⌊B.lower i * (m : ℝ)⌋₊ : ℝ) + 1 := by simp [kFn]
        linarith
      have hk_lt_m : kFn i < m := by
        exact_mod_cast hsucc_lt_up.trans_le (by nlinarith [hbi.2] : B.upper i * (m : ℝ) ≤ m)
      exact ⟨by dsimp [kFn]; omega, by omega,
        (lt_div_iff₀ hm_pos).mpr hlt_succ, (div_lt_iff₀ hm_pos).mpr hsucc_lt_up⟩
    have hxG : x ∈ G := Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_image.mpr ⟨kFn i, Finset.mem_Icc.mpr ⟨(hk_bounds i).1, (hk_bounds i).2.1⟩, rfl⟩
    have hxB : x ∈ Box.Ioo B :=
      mem_box_Ioo.mpr fun i ↦ ⟨(hk_bounds i).2.2.1, (hk_bounds i).2.2.2⟩
    exact False.elim (Set.disjoint_left.mp hB_disj hxB hxG)

/-- **Equivalence of the two definitions of $N(\varepsilon, d)$**: for $d \ge 1$, the minimum $n$
with $\mathrm{disp}^*(n, d) \le \varepsilon$ coincides with the minimum $n$ for which there exists
an $n$-element subset $X \subseteq [0, 1]^d$ satisfying $\mathrm{disp}(X) \le \varepsilon$. -/
theorem invMinDispersion_eq_sInf_exists {d : ℕ} (hd : 1 ≤ d) (ε : ℝ) :
    invMinDispersion ε d =
      sInf {n : ℕ | ∃ X : Finset (Fin d → ℝ),
        (X : Set (Fin d → ℝ)) ⊆ unitCube d ∧ X.card = n ∧
          dispersion d (X : Set (Fin d → ℝ)) ≤ ε} := by
  rw [invMinDispersion_def]
  congr 1
  ext n
  refine ⟨fun hn ↦ ?_, ?_⟩
  · obtain ⟨X, hX_sub, hX_card, hX_disp⟩ := exists_dispersion_eq_minDispersion hd n
    exact ⟨X, hX_sub, hX_card, hX_disp.trans_le hn⟩
  · rintro ⟨X, hX_sub, hX_card, hX_disp⟩
    exact (minDispersion_le_of_card_eq hX_sub hX_card).trans hX_disp

/-- For $d \ge 1$ and $\varepsilon > 0$, there exists an $N(\varepsilon, d)$-element subset
$X \subseteq [0, 1]^d$ with $\mathrm{disp}(X) \le \varepsilon$. -/
theorem exists_dispersion_le_card_eq_invMinDispersion {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : Finset (Fin d → ℝ),
      (X : Set (Fin d → ℝ)) ⊆ unitCube d ∧ X.card = invMinDispersion ε d ∧
        dispersion d (X : Set (Fin d → ℝ)) ≤ ε := by
  let S : Set ℕ := {n : ℕ | ∃ X : Finset (Fin d → ℝ),
    (X : Set (Fin d → ℝ)) ⊆ unitCube d ∧ X.card = n ∧ dispersion d (X : Set (Fin d → ℝ)) ≤ ε}
  obtain ⟨G, hG_sub, hG_disp⟩ := exists_finset_dispersion_le d hε
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨G.card, G, hG_sub, rfl, hG_disp⟩
  rwa [← invMinDispersion_eq_sInf_exists hd ε] at hmem

/-- For $d \ge 1$ and $\varepsilon > 0$, $\mathrm{disp}^*(N(\varepsilon, d), d) \le \varepsilon$. -/
theorem minDispersion_invMinDispersion_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    minDispersion (invMinDispersion ε d) d ≤ ε := by
  obtain ⟨X, hX_sub, hX_card, hX_disp⟩ := exists_dispersion_le_card_eq_invMinDispersion hd hε
  exact (minDispersion_le_of_card_eq hX_sub hX_card).trans hX_disp

/-- Galois-type characterization
$N(\varepsilon, d) \le n \iff \mathrm{disp}^*(n, d) \le \varepsilon$ for $d \ge 1$ and
$\varepsilon > 0$. -/
theorem invMinDispersion_le_iff {d n : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    invMinDispersion ε d ≤ n ↔ minDispersion n d ≤ ε :=
  ⟨fun hle ↦ (minDispersion_anti_left hd hle).trans (minDispersion_invMinDispersion_le hd hε),
    fun hdisp ↦ Nat.sInf_le hdisp⟩

/-- Strict lower-bound characterization $n < N(\varepsilon, d) \iff \varepsilon <
\mathrm{disp}^*(n, d)$ for $d \ge 1$ and $\varepsilon > 0$. -/
theorem lt_invMinDispersion_iff {d n : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    n < invMinDispersion ε d ↔ ε < minDispersion n d := by
  rw [← not_le, invMinDispersion_le_iff hd hε, not_le]

/-! ### Pigeonhole lower bounds via coordinate slabs -/

/-- The $k$-th open coordinate-$0$ slab
$\bigl(\frac{k}{n + 1}, \frac{k + 1}{n + 1}\bigr) \times (0, 1)^{d - 1}$ in $[0, 1]^d$ for
$k \in \mathrm{Fin}(n + 1)$. -/
noncomputable def slabBox {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (k : Fin (n + 1)) : Box (Fin d) where
  lower i := if i = ⟨0, hd⟩ then (k : ℝ) / ((n : ℝ) + 1) else 0
  upper i := if i = ⟨0, hd⟩ then ((k : ℝ) + 1) / ((n : ℝ) + 1) else 1
  lower_lt_upper i := by
    split_ifs
    · exact div_lt_div_of_pos_right (lt_add_one (k : ℝ)) (by positivity)
    · exact zero_lt_one

@[simp, grind =]
theorem slabBox_lower {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (k : Fin (n + 1)) (i : Fin d) :
    (slabBox hd n k).lower i = if i = ⟨0, hd⟩ then (k : ℝ) / ((n : ℝ) + 1) else 0 := by rfl

@[simp, grind =]
theorem slabBox_upper {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (k : Fin (n + 1)) (i : Fin d) :
    (slabBox hd n k).upper i = if i = ⟨0, hd⟩ then ((k : ℝ) + 1) / ((n : ℝ) + 1) else 1 := by rfl

/-- Every coordinate-$0$ slab `slabBox hd n k` is a unit sub-box of $[0, 1]^d$. -/
theorem isUnitSubbox_slabBox {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (k : Fin (n + 1)) :
    IsUnitSubbox (slabBox hd n k) := by
  rw [isUnitSubbox_iff]
  intro i
  simp only [slabBox_lower, slabBox_upper]
  split_ifs
  · refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast Nat.succ_le_of_lt k.isLt
  · exact ⟨le_rfl, le_rfl⟩

/-- Every open slab `Box.Ioo (slabBox hd n k)` has Lebesgue volume $\frac{1}{n + 1}$. -/
theorem volume_real_Ioo_slabBox {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (k : Fin (n + 1)) :
    MeasureTheory.volume.real (Box.Ioo (slabBox hd n k)) = 1 / ((n : ℝ) + 1) := by
  rw [volume_real_Ioo, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hd⟩)]
  have hfirst :
      (slabBox hd n k).upper ⟨0, hd⟩ - (slabBox hd n k).lower ⟨0, hd⟩ = 1 / ((n : ℝ) + 1) := by
    simp only [slabBox_upper, slabBox_lower, ↓reduceIte]
    ring
  have hrest : ∏ i ∈ Finset.univ.erase ⟨0, hd⟩,
      ((slabBox hd n k).upper i - (slabBox hd n k).lower i) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
  rw [hfirst, hrest, mul_one]

/-- Distinct slabs `slabBox hd n k` and `slabBox hd n l` have disjoint interiors. -/
theorem disjoint_Ioo_slabBox {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {k l : Fin (n + 1)} (hkl : k ≠ l) :
    Disjoint (Box.Ioo (slabBox hd n k)) (Box.Ioo (slabBox hd n l)) := by
  rw [Set.disjoint_left]
  intro x hxk hxl
  have hxk0 := mem_box_Ioo.mp hxk ⟨0, hd⟩
  have hxl0 := mem_box_Ioo.mp hxl ⟨0, hd⟩
  simp only [slabBox_lower, slabBox_upper, ↓reduceIte] at hxk0 hxl0
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hkl) with hlt | hgt
  · have hle : ((k : ℝ) + 1) / ((n : ℝ) + 1) ≤ (l : ℝ) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) (by positivity)
    linarith [hxk0.2, hxl0.1]
  · have hle : ((l : ℝ) + 1) / ((n : ℝ) + 1) ≤ (k : ℝ) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) (by positivity)
    linarith [hxl0.2, hxk0.1]

/-- **Pigeonhole lower bound on dispersion**: for $d \ge 1$, every $n$-element finite point set
$X \subseteq \mathbb{R}^d$ satisfies $\mathrm{disp}(X) \ge \frac{1}{n + 1}$. -/
theorem one_div_succ_le_dispersion_of_card_eq {d n : ℕ} (hd : 1 ≤ d) {X : Finset (Fin d → ℝ)}
    (hcard : X.card = n) :
    1 / ((n : ℝ) + 1) ≤ dispersion d (X : Set (Fin d → ℝ)) := by
  classical
  have hex_disj : ∃ k : Fin (n + 1),
      Disjoint (Box.Ioo (slabBox hd n k)) (X : Set (Fin d → ℝ)) := by
    by_contra! hnot
    have hex_pt : ∀ k : Fin (n + 1),
        ∃ x : Fin d → ℝ, x ∈ Box.Ioo (slabBox hd n k) ∧ x ∈ X := fun k ↦ by
      obtain ⟨x, hx⟩ := Set.not_disjoint_iff_nonempty_inter.mp (hnot k)
      exact ⟨x, hx.1, hx.2⟩
    choose f hf_slab hf_X using hex_pt
    have hinj : Set.InjOn f ((Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))) := by
      intro k _ l _ hfk_eq
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_Ioo_slabBox hd n hne) (hf_slab k) (hfk_eq ▸ hf_slab l)
    have hle_card : (Finset.univ : Finset (Fin (n + 1))).card ≤ X.card :=
      Finset.card_le_card_of_injOn (s := Finset.univ) (t := X) f (fun k _ ↦ hf_X k) hinj
    simp only [Finset.card_univ, Fintype.card_fin, hcard] at hle_card
    omega
  obtain ⟨k, hk_disj⟩ := hex_disj
  rw [← volume_real_Ioo_slabBox hd n k]
  exact le_dispersion_of_disjoint (isUnitSubbox_slabBox hd n k) hk_disj

/-- **Pigeonhole lower bound on minimal dispersion**: for $d \ge 1$ and every $n \in \mathbb{N}$,
$\mathrm{disp}^*(n, d) \ge \frac{1}{n + 1}$. -/
theorem one_div_succ_le_minDispersion {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    1 / ((n : ℝ) + 1) ≤ minDispersion n d := by
  obtain ⟨X, _, hcard, hdisp⟩ := exists_dispersion_eq_minDispersion hd n
  rw [← hdisp]
  exact one_div_succ_le_dispersion_of_card_eq hd hcard

/-- **Pigeonhole lower bound on inverse minimal dispersion**: for $d \ge 1$ and $\varepsilon > 0$,
$N(\varepsilon, d) \ge \frac{1}{\varepsilon} - 1$. -/
theorem one_div_sub_one_le_invMinDispersion {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    1 / ε - 1 ≤ (invMinDispersion ε d : ℝ) := by
  have hle := (one_div_succ_le_minDispersion hd (invMinDispersion ε d)).trans
    (minDispersion_invMinDispersion_le hd hε)
  have hrec : 1 / ε ≤ (invMinDispersion ε d : ℝ) + 1 := by
    rw [div_le_iff₀ hε]
    have hmul : 1 ≤ ε * ((invMinDispersion ε d : ℝ) + 1) :=
      (div_le_iff₀ (by positivity)).mp hle
    linarith
  linarith

end Papers.arxiv_2311_10666
