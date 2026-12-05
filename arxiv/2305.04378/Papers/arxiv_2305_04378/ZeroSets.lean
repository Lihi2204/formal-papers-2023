module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card

/-!
# Zero-Sets, Minimal Counts, and Concrete Growth Rule Families

Combinatorial foundations for two-dimensional cross-neighborhood growth rules determined by
lower sets (zero-sets) $\mathcal{Z} \subseteq \mathbb{N}^2$:

1. **Zero-sets and Young diagrams**: rectangle characterization, `YoungDiagram` order isomorphism
   for finite zero-sets, minimal counts `IsCrossMinimalCount`, recovery via
   `zeroSetOfMinimalCounts`, and $\mathbb{N}_\infty$-valued height and width.
2. **Supercritical range condition**: `IsSupercriticalCrossRange Z ρ` requiring finite height
   $\le \rho$ and (when width is finite) width $\le \rho$.
3. **Concrete zero-set families**: `bootstrapZeroSet`, `lineGrowthZeroSet`,
   `perturbedLineZeroSet`, `finiteLZeroSet`, and `infiniteLZeroSet`.

## Main declarations

- `Papers.arxiv_2305_04378.finiteZeroSetOrderIsoYoungDiagram`,
  `Papers.arxiv_2305_04378.IsCrossMinimalCount`,
  `Papers.arxiv_2305_04378.zeroSetOfMinimalCounts`,
  `Papers.arxiv_2305_04378.zeroSetHeight`,
  `Papers.arxiv_2305_04378.zeroSetWidth`,
  `Papers.arxiv_2305_04378.IsSupercriticalCrossRange`.
- `Papers.arxiv_2305_04378.bootstrapZeroSet`,
  `Papers.arxiv_2305_04378.lineGrowthZeroSet`,
  `Papers.arxiv_2305_04378.perturbedLineZeroSet`,
  `Papers.arxiv_2305_04378.finiteLZeroSet`,
  `Papers.arxiv_2305_04378.infiniteLZeroSet`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- `\label{sec-intro}` (lines 269–375): zero-sets, minimal counts, Young diagrams, supercritical
  range constraints, and concrete zero-set families (`thm-bp`, `thm-line`, `thm-L-finite`,
  `thm-L-infinite`, `prop-line-perturbed`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_04378

section ZeroSets

/-- A subset $\mathcal{Z} \subseteq \mathbb{N}^2$ is a lower set (zero-set) if and only if
$(u, v) \in \mathcal{Z}$ implies $[0, u] \times [0, v] \subseteq \mathcal{Z}$. -/
theorem isLowerSet_prod_nat_iff {Z : Set (ℕ × ℕ)} :
    IsLowerSet Z ↔ ∀ u v : ℕ, (u, v) ∈ Z → Set.Iic u ×ˢ Set.Iic v ⊆ Z := by
  refine ⟨fun hZ u v huv p hp ↦ ?_, fun h a b hba ha ↦ ?_⟩
  · exact hZ (Prod.mk_le_mk.mpr ⟨hp.1, hp.2⟩) huv
  · exact h a.1 a.2 ha ⟨hba.1, hba.2⟩

/-- Order isomorphism between finite lower sets (zero-sets) in $\mathbb{N}^2$ and
`YoungDiagram`. -/
noncomputable def finiteZeroSetOrderIsoYoungDiagram :
    {Z : Set (ℕ × ℕ) // IsLowerSet Z ∧ Z.Finite} ≃o YoungDiagram where
  toFun Z := { cells := Z.2.2.toFinset, isLowerSet := by simpa using Z.2.1 }
  invFun μ := ⟨(μ : Set (ℕ × ℕ)), μ.isLowerSet, μ.cells.finite_toSet⟩
  left_inv Z := by ext x; simp
  right_inv μ := YoungDiagram.ext (by simp)
  map_rel_iff' {Z₁ Z₂} := by
    change Z₁.2.2.toFinset ⊆ Z₂.2.2.toFinset ↔ Z₁.1 ⊆ Z₂.1
    simp

@[simp] theorem coe_finiteZeroSetOrderIsoYoungDiagram_apply
    (Z : {Z : Set (ℕ × ℕ) // IsLowerSet Z ∧ Z.Finite}) :
    (finiteZeroSetOrderIsoYoungDiagram Z : Set (ℕ × ℕ)) = Z.1 := by
  change (Z.2.2.toFinset : Set (ℕ × ℕ)) = Z.1; simp

@[simp] theorem mem_finiteZeroSetOrderIsoYoungDiagram_apply
    (Z : {Z : Set (ℕ × ℕ) // IsLowerSet Z ∧ Z.Finite}) (p : ℕ × ℕ) :
    p ∈ finiteZeroSetOrderIsoYoungDiagram Z ↔ p ∈ Z.1 := by
  rw [← SetLike.mem_coe, coe_finiteZeroSetOrderIsoYoungDiagram_apply]

@[simp] theorem finiteZeroSetOrderIsoYoungDiagram_symm_apply (μ : YoungDiagram) :
    (finiteZeroSetOrderIsoYoungDiagram.symm μ).1 = (μ : Set (ℕ × ℕ)) := by rfl

/-- A pair $p = (u_0, v_0) \in \mathbb{N}^2$ is a minimal count of $\mathcal{Z}$ if
$p \notin \mathcal{Z}$, either $u_0 = 0$ or $(u_0 - 1, v_0) \in \mathcal{Z}$, and either
$v_0 = 0$ or $(u_0, v_0 - 1) \in \mathcal{Z}$. -/
def IsCrossMinimalCount (Z : Set (ℕ × ℕ)) (p : ℕ × ℕ) : Prop :=
  p ∉ Z ∧ (p.1 = 0 ∨ (p.1 - 1, p.2) ∈ Z) ∧ (p.2 = 0 ∨ (p.1, p.2 - 1) ∈ Z)

theorem isCrossMinimalCount_def (Z : Set (ℕ × ℕ)) (p : ℕ × ℕ) : IsCrossMinimalCount Z p =
    (p ∉ Z ∧ (p.1 = 0 ∨ (p.1 - 1, p.2) ∈ Z) ∧ (p.2 = 0 ∨ (p.1, p.2 - 1) ∈ Z)) := by rfl

@[simp, grind =] theorem isCrossMinimalCount_iff {Z : Set (ℕ × ℕ)} {p : ℕ × ℕ} :
    IsCrossMinimalCount Z p ↔
      p ∉ Z ∧ (p.1 = 0 ∨ (p.1 - 1, p.2) ∈ Z) ∧ (p.2 = 0 ∨ (p.1, p.2 - 1) ∈ Z) := by
  exact Iff.rfl

/-- Lower set in $\mathbb{N}^2$ cut out by avoiding the upward closures of
$M \subseteq \mathbb{N}^2$. -/
def zeroSetOfMinimalCounts (M : Set (ℕ × ℕ)) : Set (ℕ × ℕ) := {q | ¬ ∃ p ∈ M, p ≤ q}

theorem zeroSetOfMinimalCounts_def (M : Set (ℕ × ℕ)) :
    zeroSetOfMinimalCounts M = {q | ¬ ∃ p ∈ M, p ≤ q} := by rfl

@[simp, grind =] theorem mem_zeroSetOfMinimalCounts {M : Set (ℕ × ℕ)} {q : ℕ × ℕ} :
    q ∈ zeroSetOfMinimalCounts M ↔ ∀ p ∈ M, ¬ p ≤ q := by simp [zeroSetOfMinimalCounts]

/-- Any subset $M \subseteq \mathbb{N}^2$ cuts out a lower set via `zeroSetOfMinimalCounts`. -/
theorem isLowerSet_zeroSetOfMinimalCounts (M : Set (ℕ × ℕ)) :
    IsLowerSet (zeroSetOfMinimalCounts M) := by
  intro q₂ q₁ hq hq₂; rw [mem_zeroSetOfMinimalCounts] at hq₂ ⊢
  exact fun p hp hpq₁ ↦ hq₂ p hp (hpq₁.trans hq)

private lemma exists_minimalCount_le_of_notMem {Z : Set (ℕ × ℕ)} :
    ∀ (s : ℕ) (q : ℕ × ℕ), q.1 + q.2 = s → q ∉ Z → ∃ p, IsCrossMinimalCount Z p ∧ p ≤ q := by
  intro s; induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro q hsum hq
    by_cases h1 : q.1 = 0 ∨ (q.1 - 1, q.2) ∈ Z
    · by_cases h2 : q.2 = 0 ∨ (q.1, q.2 - 1) ∈ Z
      · exact ⟨q, ⟨hq, h1, h2⟩, le_rfl⟩
      · push Not at h2
        obtain ⟨p, hp, hpq⟩ := ih (q.1 + (q.2 - 1)) (by omega) (q.1, q.2 - 1) rfl h2.2
        exact ⟨p, hp, hpq.trans (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.sub_le _ _⟩)⟩
    · push Not at h1
      obtain ⟨p, hp, hpq⟩ := ih ((q.1 - 1) + q.2) (by omega) (q.1 - 1, q.2) rfl h1.2
      exact ⟨p, hp, hpq.trans (Prod.mk_le_mk.mpr ⟨Nat.sub_le _ _, le_rfl⟩)⟩

/-- Every lower set $\mathcal{Z} \subseteq \mathbb{N}^2$ is uniquely recovered from its set of
minimal counts. -/
theorem eq_zeroSetOfMinimalCounts_of_isLowerSet {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z) :
    Z = zeroSetOfMinimalCounts {p | IsCrossMinimalCount Z p} := by
  ext q; rw [mem_zeroSetOfMinimalCounts]
  refine ⟨fun hq p hp hpq ↦ hp.1 (hZ hpq hq), fun h ↦ by_contra fun hq ↦ ?_⟩
  obtain ⟨p, hp, hpq⟩ := exists_minimalCount_le_of_notMem (q.1 + q.2) q rfl hq
  exact h p hp hpq

/-- Height $|\mathcal{Z} \cap (\{0\} \times \mathbb{N})|$ of $\mathcal{Z} \subseteq \mathbb{N}^2$,
valued in $\mathbb{N}_\infty$. -/
noncomputable def zeroSetHeight (Z : Set (ℕ × ℕ)) : ℕ∞ := {v : ℕ | (0, v) ∈ Z}.encard
theorem zeroSetHeight_def (Z : Set (ℕ × ℕ)) :
    zeroSetHeight Z = {v : ℕ | (0, v) ∈ Z}.encard := by rfl

/-- Width $|\mathcal{Z} \cap (\mathbb{N} \times \{0\})|$ of $\mathcal{Z} \subseteq \mathbb{N}^2$,
valued in $\mathbb{N}_\infty$. -/
noncomputable def zeroSetWidth (Z : Set (ℕ × ℕ)) : ℕ∞ := {u : ℕ | (u, 0) ∈ Z}.encard
theorem zeroSetWidth_def (Z : Set (ℕ × ℕ)) :
    zeroSetWidth Z = {u : ℕ | (u, 0) ∈ Z}.encard := by rfl

theorem zeroSetHeight_mono {Z₁ Z₂ : Set (ℕ × ℕ)} (h : Z₁ ⊆ Z₂) :
    zeroSetHeight Z₁ ≤ zeroSetHeight Z₂ := by
  rw [zeroSetHeight_def, zeroSetHeight_def]; exact Set.encard_le_encard fun _ hv ↦ h hv

theorem zeroSetWidth_mono {Z₁ Z₂ : Set (ℕ × ℕ)} (h : Z₁ ⊆ Z₂) :
    zeroSetWidth Z₁ ≤ zeroSetWidth Z₂ := by
  rw [zeroSetWidth_def, zeroSetWidth_def]; exact Set.encard_le_encard fun _ hu ↦ h hu

@[simp] theorem zeroSetHeight_preimage_swap (Z : Set (ℕ × ℕ)) :
    zeroSetHeight (Prod.swap ⁻¹' Z) = zeroSetWidth Z := by rfl
@[simp] theorem zeroSetWidth_preimage_swap (Z : Set (ℕ × ℕ)) :
    zeroSetWidth (Prod.swap ⁻¹' Z) = zeroSetHeight Z := by rfl

private lemma encard_Iic_nat (n : ℕ) : (Set.Iic n).encard = ((n + 1 : ℕ) : ℕ∞) := by
  rw [show Set.Iic n = {k : ℕ | k < n + 1} from Set.ext fun _ ↦ by simp, Set.Nat.encard_range]

/-- For a lower set $\mathcal{Z} \subseteq \mathbb{N}^2$, $(0, v) \in \mathcal{Z}$ if and only if
$(v : \mathbb{N}_\infty) < \mathrm{zeroSetHeight}(\mathcal{Z})$. -/
theorem mem_zero_right_iff_lt_zeroSetHeight {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z) {v : ℕ} :
    (0, v) ∈ Z ↔ (v : ℕ∞) < zeroSetHeight Z := by
  rw [zeroSetHeight_def]
  refine ⟨fun hv ↦ ?_, fun hv ↦ by_contra fun hnot ↦ ?_⟩
  · have hsub : Set.Iic v ⊆ {w : ℕ | (0, w) ∈ Z} :=
      fun w hw ↦ hZ (Prod.mk_le_mk.mpr ⟨le_rfl, hw⟩) hv
    exact (Nat.cast_lt.mpr (Nat.lt_succ_self v)).trans_le
      ((encard_Iic_nat v).symm.trans_le (Set.encard_le_encard hsub))
  · have hsub : {w : ℕ | (0, w) ∈ Z} ⊆ {w : ℕ | w < v} := fun w hw ↦
      by_contra fun hge ↦ hnot (hZ (Prod.mk_le_mk.mpr ⟨le_rfl, le_of_not_gt hge⟩) hw)
    exact not_lt_of_ge ((Set.encard_le_encard hsub).trans_eq (Set.Nat.encard_range v)) hv

/-- If a lower set $\mathcal{Z} \subseteq \mathbb{N}^2$ has finite height $h$, its vertical-axis
slice is $[0, h - 1]$. -/
theorem mem_zero_right_iff_of_zeroSetHeight_eq_coe {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z)
    {h : ℕ} (hh : zeroSetHeight Z = (h : ℕ∞)) (v : ℕ) : (0, v) ∈ Z ↔ v < h := by
  rw [mem_zero_right_iff_lt_zeroSetHeight hZ, hh, Nat.cast_lt]

theorem notMem_zero_of_zeroSetHeight_eq_coe {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z)
    {h : ℕ} (hh : zeroSetHeight Z = (h : ℕ∞)) : (0, h) ∉ Z := by
  rw [mem_zero_right_iff_of_zeroSetHeight_eq_coe hZ hh]; exact lt_irrefl h

/-- For a lower set $\mathcal{Z} \subseteq \mathbb{N}^2$, $(u, 0) \in \mathcal{Z}$ if and only if
$(u : \mathbb{N}_\infty) < \mathrm{zeroSetWidth}(\mathcal{Z})$. -/
theorem mem_zero_left_iff_lt_zeroSetWidth {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z) {u : ℕ} :
    (u, 0) ∈ Z ↔ (u : ℕ∞) < zeroSetWidth Z :=
  mem_zero_right_iff_lt_zeroSetHeight (Z := Prod.swap ⁻¹' Z)
    (fun _ _ hpq hq ↦ hZ (Prod.mk_le_mk.mpr ⟨hpq.2, hpq.1⟩) hq) (v := u)

/-- If a lower set $\mathcal{Z} \subseteq \mathbb{N}^2$ has finite width $w$, its horizontal-axis
slice is $[0, w - 1]$. -/
theorem mem_zero_left_iff_of_zeroSetWidth_eq_coe {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z)
    {w : ℕ} (hw : zeroSetWidth Z = (w : ℕ∞)) (u : ℕ) : (u, 0) ∈ Z ↔ u < w := by
  rw [mem_zero_left_iff_lt_zeroSetWidth hZ, hw, Nat.cast_lt]

theorem notMem_zero_of_zeroSetWidth_eq_coe {Z : Set (ℕ × ℕ)} (hZ : IsLowerSet Z)
    {w : ℕ} (hw : zeroSetWidth Z = (w : ℕ∞)) : (w, 0) ∉ Z := by
  rw [mem_zero_left_iff_of_zeroSetWidth_eq_coe hZ hw]; exact lt_irrefl w

/-- Supercritical range condition: $\mathcal{Z}$ is a lower set of finite height at most $\rho$,
and if its width is finite then its width is also at most $\rho$. -/
def IsSupercriticalCrossRange (Z : Set (ℕ × ℕ)) (ρ : ℕ) : Prop :=
  IsLowerSet Z ∧ zeroSetHeight Z ≤ (ρ : ℕ∞) ∧ (zeroSetWidth Z ≠ ⊤ → zeroSetWidth Z ≤ (ρ : ℕ∞))

theorem isSupercriticalCrossRange_def (Z : Set (ℕ × ℕ)) (ρ : ℕ) : IsSupercriticalCrossRange Z ρ =
    (IsLowerSet Z ∧ zeroSetHeight Z ≤ (ρ : ℕ∞) ∧
      (zeroSetWidth Z ≠ ⊤ → zeroSetWidth Z ≤ (ρ : ℕ∞))) := by rfl

/-- Transpose symmetry of `IsSupercriticalCrossRange` when the width of $\mathcal{Z}$ is
finite. -/
theorem IsSupercriticalCrossRange.preimage_swap {Z : Set (ℕ × ℕ)} {ρ : ℕ}
    (h : IsSupercriticalCrossRange Z ρ) (hw : zeroSetWidth Z ≠ ⊤) :
    IsSupercriticalCrossRange (Prod.swap ⁻¹' Z) ρ := by
  rw [isSupercriticalCrossRange_def] at h ⊢
  exact ⟨fun _ _ hpq hq ↦ h.1 (Prod.mk_le_mk.mpr ⟨hpq.2, hpq.1⟩) hq,
    by simpa using h.2.2 hw, fun _ ↦ by simpa using h.2.1⟩

private lemma encard_lt_eq (s : ℕ) {P : ℕ → Prop} (h : ∀ k, P k ↔ k < s) :
    {k | P k}.encard = (s : ℕ∞) := by
  rw [show {k | P k} = {k | k < s} from Set.ext h, Set.Nat.encard_range]

/-- Triangular zero-set $\mathcal{Z} = \{(u, v) \in \mathbb{N}^2 : u + v < r\}$ of threshold-$r$
bootstrap percolation. -/
def bootstrapZeroSet (r : ℕ) : Set (ℕ × ℕ) := {p | p.1 + p.2 < r}
theorem bootstrapZeroSet_def (r : ℕ) : bootstrapZeroSet r = {p | p.1 + p.2 < r} := by rfl
@[simp, grind =] theorem mem_bootstrapZeroSet {r : ℕ} {p : ℕ × ℕ} :
    p ∈ bootstrapZeroSet r ↔ p.1 + p.2 < r := by exact Iff.rfl

theorem isLowerSet_bootstrapZeroSet (r : ℕ) : IsLowerSet (bootstrapZeroSet r) := by
  intro a b hba ha; simp only [mem_bootstrapZeroSet] at ha ⊢
  have h1 : b.1 ≤ a.1 := hba.1; have h2 : b.2 ≤ a.2 := hba.2; omega

@[simp] theorem zeroSetHeight_bootstrapZeroSet (r : ℕ) :
    zeroSetHeight (bootstrapZeroSet r) = (r : ℕ∞) := by
  rw [zeroSetHeight_def]; exact encard_lt_eq r fun _ ↦ by simp

@[simp] theorem zeroSetWidth_bootstrapZeroSet (r : ℕ) :
    zeroSetWidth (bootstrapZeroSet r) = (r : ℕ∞) := by
  rw [zeroSetWidth_def]; exact encard_lt_eq r fun _ ↦ by simp

@[simp] theorem isSupercriticalCrossRange_bootstrapZeroSet {r ρ : ℕ} :
    IsSupercriticalCrossRange (bootstrapZeroSet r) ρ ↔ r ≤ ρ := by
  simp [isSupercriticalCrossRange_def, isLowerSet_bootstrapZeroSet]

/-- Rectangular zero-set $\mathcal{Z} = [0, r - 1] \times [0, s - 1]$ of line growth. -/
def lineGrowthZeroSet (r s : ℕ) : Set (ℕ × ℕ) := {p | p.1 < r ∧ p.2 < s}
theorem lineGrowthZeroSet_def (r s : ℕ) :
    lineGrowthZeroSet r s = {p | p.1 < r ∧ p.2 < s} := by rfl
@[simp, grind =] theorem mem_lineGrowthZeroSet {r s : ℕ} {p : ℕ × ℕ} :
    p ∈ lineGrowthZeroSet r s ↔ p.1 < r ∧ p.2 < s := by exact Iff.rfl

theorem isLowerSet_lineGrowthZeroSet (r s : ℕ) : IsLowerSet (lineGrowthZeroSet r s) :=
  fun _ _ hpq hq ↦ ⟨lt_of_le_of_lt hpq.1 hq.1, lt_of_le_of_lt hpq.2 hq.2⟩

theorem zeroSetHeight_lineGrowthZeroSet {r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    zeroSetHeight (lineGrowthZeroSet r s) = (s : ℕ∞) := by
  rw [zeroSetHeight_def]; exact encard_lt_eq s fun _ ↦ by simp; omega

theorem zeroSetWidth_lineGrowthZeroSet (r : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    zeroSetWidth (lineGrowthZeroSet r s) = (r : ℕ∞) := by
  rw [zeroSetWidth_def]; exact encard_lt_eq r fun _ ↦ by simp; omega

theorem isSupercriticalCrossRange_lineGrowthZeroSet {r s ρ : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    IsSupercriticalCrossRange (lineGrowthZeroSet r s) ρ ↔ s ≤ ρ ∧ r ≤ ρ := by
  simp [isSupercriticalCrossRange_def, isLowerSet_lineGrowthZeroSet,
    zeroSetHeight_lineGrowthZeroSet hr, zeroSetWidth_lineGrowthZeroSet r hs]

/-- Perturbed line-growth zero-set $[0, r - 1] \times [0, s - 1] \setminus \{(r - 1, s - 1)\}$. -/
def perturbedLineZeroSet (r s : ℕ) : Set (ℕ × ℕ) := lineGrowthZeroSet r s \ {(r - 1, s - 1)}
theorem perturbedLineZeroSet_def (r s : ℕ) :
    perturbedLineZeroSet r s = lineGrowthZeroSet r s \ {(r - 1, s - 1)} := by rfl
@[simp, grind =] theorem mem_perturbedLineZeroSet {r s : ℕ} {p : ℕ × ℕ} :
    p ∈ perturbedLineZeroSet r s ↔ (p.1 < r ∧ p.2 < s) ∧ p ≠ (r - 1, s - 1) := by
  simp [perturbedLineZeroSet]

theorem isLowerSet_perturbedLineZeroSet (r s : ℕ) : IsLowerSet (perturbedLineZeroSet r s) := by
  intro a b hba ha; rw [mem_perturbedLineZeroSet] at ha ⊢
  have hb1 : b.1 ≤ a.1 := hba.1; have hb2 : b.2 ≤ a.2 := hba.2
  refine ⟨⟨lt_of_le_of_lt hb1 ha.1.1, lt_of_le_of_lt hb2 ha.1.2⟩, fun h ↦ ha.2 ?_⟩
  subst h; ext <;> dsimp at hb1 hb2 ⊢ <;> omega

theorem zeroSetHeight_perturbedLineZeroSet {r : ℕ} (hr : 2 ≤ r) (s : ℕ) :
    zeroSetHeight (perturbedLineZeroSet r s) = (s : ℕ∞) := by
  rw [zeroSetHeight_def]; exact encard_lt_eq s fun _ ↦ by simp; omega

theorem zeroSetWidth_perturbedLineZeroSet (r : ℕ) {s : ℕ} (hs : 2 ≤ s) :
    zeroSetWidth (perturbedLineZeroSet r s) = (r : ℕ∞) := by
  rw [zeroSetWidth_def]; exact encard_lt_eq r fun _ ↦ by simp; omega

theorem isSupercriticalCrossRange_perturbedLineZeroSet {r s ρ : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    IsSupercriticalCrossRange (perturbedLineZeroSet r s) ρ ↔ s ≤ ρ ∧ r ≤ ρ := by
  simp [isSupercriticalCrossRange_def, isLowerSet_perturbedLineZeroSet,
    zeroSetHeight_perturbedLineZeroSet hr, zeroSetWidth_perturbedLineZeroSet r hs]

/-- Minimal counts of `perturbedLineZeroSet r s` when $2 \le r$ and $2 \le s$. -/
theorem minimalCounts_perturbedLineZeroSet {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    {p | IsCrossMinimalCount (perturbedLineZeroSet r s) p} =
      {(0, s), (r - 1, s - 1), (r, 0)} := by
  ext ⟨u, v⟩; simp only [Set.mem_ofPred_eq, isCrossMinimalCount_iff, mem_perturbedLineZeroSet,
    ne_eq, Prod.mk.injEq, Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- Finite L-shaped zero-set $\{(u, v) \in \mathbb{N}^2 : u < r \land v < r \land (u < s_1 \lor
v < s_2)\}$. -/
def finiteLZeroSet (r s₁ s₂ : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 < r ∧ p.2 < r ∧ (p.1 < s₁ ∨ p.2 < s₂)}
theorem finiteLZeroSet_def (r s₁ s₂ : ℕ) :
    finiteLZeroSet r s₁ s₂ = {p | p.1 < r ∧ p.2 < r ∧ (p.1 < s₁ ∨ p.2 < s₂)} := by rfl
@[simp, grind =] theorem mem_finiteLZeroSet {r s₁ s₂ : ℕ} {p : ℕ × ℕ} :
    p ∈ finiteLZeroSet r s₁ s₂ ↔ p.1 < r ∧ p.2 < r ∧ (p.1 < s₁ ∨ p.2 < s₂) := by exact Iff.rfl

theorem isLowerSet_finiteLZeroSet (r s₁ s₂ : ℕ) : IsLowerSet (finiteLZeroSet r s₁ s₂) :=
  fun _ _ hpq hq ↦ ⟨lt_of_le_of_lt hpq.1 hq.1, lt_of_le_of_lt hpq.2 hq.2.1,
    hq.2.2.imp (lt_of_le_of_lt hpq.1) (lt_of_le_of_lt hpq.2)⟩

theorem zeroSetHeight_finiteLZeroSet (r : ℕ) {s₁ : ℕ} (hs₁ : 1 ≤ s₁) (s₂ : ℕ) :
    zeroSetHeight (finiteLZeroSet r s₁ s₂) = (r : ℕ∞) := by
  rw [zeroSetHeight_def]; exact encard_lt_eq r fun _ ↦ by simp; omega

theorem zeroSetWidth_finiteLZeroSet (r s₁ : ℕ) {s₂ : ℕ} (hs₂ : 1 ≤ s₂) :
    zeroSetWidth (finiteLZeroSet r s₁ s₂) = (r : ℕ∞) := by
  rw [zeroSetWidth_def]; exact encard_lt_eq r fun _ ↦ by simp; omega

theorem isSupercriticalCrossRange_finiteLZeroSet {r s₁ s₂ ρ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    IsSupercriticalCrossRange (finiteLZeroSet r s₁ s₂) ρ ↔ r ≤ ρ := by
  simp [isSupercriticalCrossRange_def, isLowerSet_finiteLZeroSet,
    zeroSetHeight_finiteLZeroSet r hs₁, zeroSetWidth_finiteLZeroSet r s₁ hs₂]

/-- Minimal counts of `finiteLZeroSet r s₁ s₂` for $1 \le s_1 < r$ and $1 \le s_2 < r$. -/
theorem minimalCounts_finiteLZeroSet {r s₁ s₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₁r : s₁ < r) (hs₂ : 1 ≤ s₂) (hs₂r : s₂ < r) :
    {p | IsCrossMinimalCount (finiteLZeroSet r s₁ s₂) p} = {(0, r), (s₁, s₂), (r, 0)} := by
  ext ⟨u, v⟩; simp only [Set.mem_ofPred_eq, isCrossMinimalCount_iff, mem_finiteLZeroSet,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; omega

/-- Minimal-count presentation of `finiteLZeroSet r s₁ s₂` for $1 \le s_1 < r$ and
$1 \le s_2 < r$. -/
theorem finiteLZeroSet_eq_zeroSetOfMinimalCounts {r s₁ s₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₁r : s₁ < r) (hs₂ : 1 ≤ s₂) (hs₂r : s₂ < r) :
    finiteLZeroSet r s₁ s₂ = zeroSetOfMinimalCounts {(0, r), (s₁, s₂), (r, 0)} := by
  rw [eq_zeroSetOfMinimalCounts_of_isLowerSet (isLowerSet_finiteLZeroSet r s₁ s₂),
    minimalCounts_finiteLZeroSet hs₁ hs₁r hs₂ hs₂r]

/-- Infinite L-shaped zero-set $\{(u, v) \in \mathbb{N}^2 : v < r \land (u < s_1 \lor
v < s_2)\}$. -/
def infiniteLZeroSet (r s₁ s₂ : ℕ) : Set (ℕ × ℕ) := {p | p.2 < r ∧ (p.1 < s₁ ∨ p.2 < s₂)}
theorem infiniteLZeroSet_def (r s₁ s₂ : ℕ) :
    infiniteLZeroSet r s₁ s₂ = {p | p.2 < r ∧ (p.1 < s₁ ∨ p.2 < s₂)} := by rfl
@[simp, grind =] theorem mem_infiniteLZeroSet {r s₁ s₂ : ℕ} {p : ℕ × ℕ} :
    p ∈ infiniteLZeroSet r s₁ s₂ ↔ p.2 < r ∧ (p.1 < s₁ ∨ p.2 < s₂) := by exact Iff.rfl

theorem isLowerSet_infiniteLZeroSet (r s₁ s₂ : ℕ) : IsLowerSet (infiniteLZeroSet r s₁ s₂) :=
  fun _ _ hpq hq ↦ ⟨lt_of_le_of_lt hpq.2 hq.1,
    hq.2.imp (lt_of_le_of_lt hpq.1) (lt_of_le_of_lt hpq.2)⟩

/-- Minimal counts of `infiniteLZeroSet r s₁ s₂` for $1 \le s_1$ and $1 \le s_2 < r$. -/
theorem minimalCounts_infiniteLZeroSet {r s₁ s₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₂r : s₂ < r) :
    {p | IsCrossMinimalCount (infiniteLZeroSet r s₁ s₂) p} = {(0, r), (s₁, s₂)} := by
  ext ⟨u, v⟩; simp only [Set.mem_ofPred_eq, isCrossMinimalCount_iff, mem_infiniteLZeroSet,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]; omega

/-- Minimal-count presentation of `infiniteLZeroSet r s₁ s₂` for $1 \le s_1$ and
$1 \le s_2 < r$. -/
theorem infiniteLZeroSet_eq_zeroSetOfMinimalCounts {r s₁ s₂ : ℕ}
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₂r : s₂ < r) :
    infiniteLZeroSet r s₁ s₂ = zeroSetOfMinimalCounts {(0, r), (s₁, s₂)} := by
  rw [eq_zeroSetOfMinimalCounts_of_isLowerSet (isLowerSet_infiniteLZeroSet r s₁ s₂),
    minimalCounts_infiniteLZeroSet hs₁ hs₂ hs₂r]

theorem zeroSetHeight_infiniteLZeroSet (r : ℕ) {s₁ : ℕ} (hs₁ : 1 ≤ s₁) (s₂ : ℕ) :
    zeroSetHeight (infiniteLZeroSet r s₁ s₂) = (r : ℕ∞) := by
  rw [zeroSetHeight_def]; exact encard_lt_eq r fun _ ↦ by simp; omega

theorem zeroSetWidth_infiniteLZeroSet {r : ℕ} (hr : 1 ≤ r) (s₁ : ℕ) {s₂ : ℕ} (hs₂ : 1 ≤ s₂) :
    zeroSetWidth (infiniteLZeroSet r s₁ s₂) = ⊤ := by
  rw [zeroSetWidth_def, show {u : ℕ | (u, 0) ∈ infiniteLZeroSet r s₁ s₂} = Set.univ from
    Set.ext fun u ↦ by simp; omega, Set.encard_univ, ENat.card_eq_top_of_infinite]

theorem isSupercriticalCrossRange_infiniteLZeroSet {r s₁ s₂ ρ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) :
    IsSupercriticalCrossRange (infiniteLZeroSet r s₁ s₂) ρ ↔ r ≤ ρ := by
  rcases eq_or_ne r 0 with rfl | hr
  · have hempty : infiniteLZeroSet 0 s₁ s₂ = ∅ := by ext p; simp
    simp [isSupercriticalCrossRange_def, hempty, zeroSetHeight_def, zeroSetWidth_def,
      isLowerSet_empty]
  · simp [isSupercriticalCrossRange_def, isLowerSet_infiniteLZeroSet,
      zeroSetHeight_infiniteLZeroSet r hs₁,
      zeroSetWidth_infiniteLZeroSet (Nat.one_le_iff_ne_zero.mpr hr) s₁ hs₂]

end ZeroSets

end Papers.arxiv_2305_04378
